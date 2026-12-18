-- Prove2me | Theorems.hex_74.hex_03.Thm_StochGameMemory_corollary_1_time_dependent_memory
-- name    : StochGameMemory.corollary_1_time_dependent_memory
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:58.005906+00:00
-- url     : https://prove2.me/theorems/7403368c-6a77-54c2-a564-5da5e8c3bd55
-- title:
--   Corollary 1 (Time-dependent memory updating) — uniform ε-optimal strategies whose memory never exceeds K_ε ln n
-- statement:
--   **Corollary 1 (Time-dependent memory updating)** (p. 9, PDF 10). For every finite stochastic game $\Gamma=\langle Z,I,J,r,q\rangle$ there is $C>0$ such that for every $\varepsilon>0$ there are a memory process $(m_t)$ with time-dependent memory updating ($m_1=0$), an $(m_t)$-based strategy $\sigma$ with time-independent choice of actions, and positive numbers $K_\varepsilon\le C/\varepsilon$ (for $\varepsilon<1$) and $n_\varepsilon$, such that for every $(\overline m_t)$-based strategy $\tau$ of Player 2 and every initial state $z_1$: inequality (3), $\gamma_n(\sigma,\tau)\ge v(z_1)-\varepsilon$ for all $n\ge n_\varepsilon$, holds, and almost surely $m_n\le K_\varepsilon\ln n$ for all $n\ge1$ (7).
--
--   Differences from the source:
--   - generalization: the initial state z_1 of the game, fixed → ∀ z₁, quantified after σ, K_ε and n_ε; reason: the construction and n_ε = 72/(ε²λ(M)) do not depend on z_1; fixing z₁ gives the printed claim
--   - reading: K_ε = O(1/ε) → ∃ C > 0 (after Γ, before ε) with K_ε ≤ C/ε whenever ε < 1; reason: O(1/ε) as ε → 0+, with C allowed to depend on Γ by the printed order "Let Γ … For every ε > 0 … constants K_ε = O(1/ε)"
--   - reading: memory process: law of m_{t+1} is σ_m(t, m_t, i_t, j_t, z_{t+1}), m_1 = 0 (PDF 8) → σm reads (m_t, i_t, j_t, z_{t+1}) only (not z_t), with m₁ = 0; reason: the paper's definition taken literally; Section 4's process reads z_t, which the paper says can be encoded into the memory (PDF 8); the strict reading is the stronger statement and is flagged for the moderator
--   - reading: (m̄_t)-based strategy τ of Player 2 → any map from public histories (z_1, m_1, i_1, j_1, …, z_t, m_t) to Δ(J); reason: the overline on the rendered page (PDF 9, 12) means the whole public history; the class contains every (t, z_t, m_t)-based strategy
--   - reading: m_n ≤ K_ε ln n ∀ n ≥ 1 (surely) → P_{σ,τ}-almost surely, for all n ≥ 1, for every τ and z₁; reason: on the path space "surely" can only refer to realizations the process can produce; paths outside the support have probability 0
--   - reading: v_λ, the value of the λ-discounted game (Shapley [29]) → discValue: the fixed point of the Shapley operator (local matrix-game values, published IsMatVal); reason: Shapley [29], the paper's citation for v_λ: for 0 < λ ≤ 1 the value is the unique fixed point (published shapley_fixed_point)
--   - encoding: v(z) = lim_{λ→0+} v_λ(z) → limUnder (𝓝[>] 0) (fun λ => v_λ z); reason: the limit exists by Bewley-Kohlberg [4], so limUnder is that limit
--   - encoding: P_{σ,τ} on plays and memory sequences → Ionescu-Tulcea trajectory measure (Kernel.trajMeasure) on ℕ → Z × Mem × I × J, coordinate t−1 holding stage t; reason: same law: actions drawn independently given the public history, then z_{t+1} ~ p, then m_{t+1} ~ σ_m
--   - encoding: finite state and action sets Z, I, J → Fintype with Nonempty Z, I, J; reason: a game has a state and actions for both players; mixed actions in Δ(I) exist only for nonempty I
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Corollary 1 (Time-dependent memory updating), p. 9 (PDF 10)

import Mathlib
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Filter

namespace StochGameMemory

/-- **Corollary 1 (Time-dependent memory updating)** (arXiv:2505.02623v1, p. 9, PDF 10). In every
finite stochastic game `Γ` there is `C > 0` such that for every `ε > 0` there exist a memory
process `σm` with time-dependent updating (`m_1 = 0`), a time-independent `(m_t)`-based action
rule `σα` of Player 1 and positive constants `K_ε ≤ C/ε` (when `ε < 1`) and `n_ε` such that for
every `(m̄_t)`-based strategy `τ` of Player 2 and every initial state `z₁`: inequality (3)
`γ_n ≥ v(z₁) − ε` holds for all `n ≥ n_ε`, and almost surely `m_n ≤ K_ε ln n` for all `n ≥ 1`
(inequality (7)). -/
theorem corollary_1_time_dependent_memory
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σm : MemoryProcess Z I J ℕ) (σα : StationaryMemStrategy Z I ℕ) (K nε : ℝ),
        0 < K ∧ 0 < nε ∧ (ε < 1 → K ≤ C / ε) ∧
        ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z),
          -- inequality (3)
          (∀ n : ℕ, nε ≤ n →
            Γ.limValue z₁ - ε ≤ gammaN Γ (Γ.strictPlayMeasure 0 σm σα.toStrategy τ z₁) n) ∧
          -- inequality (7)
          (∀ᵐ ω ∂(Γ.strictPlayMeasure 0 σm σα.toStrategy τ z₁),
            ∀ n : ℕ, 1 ≤ n → ((memAt ω n : ℕ) : ℝ) ≤ K * Real.log n) := by sorry

end StochGameMemory
