-- Prove2me | Theorems.hex_6a.hex_36.Thm_StochGameMemory_theorem_1_log_public_memory_uniform_eps_optimal
-- name    : StochGameMemory.theorem_1_log_public_memory_uniform_eps_optimal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:57.749523+00:00
-- url     : https://prove2.me/theorems/6a3655f8-9b60-5a56-9f37-3a39edcd5bd2
-- title:
--   Theorem 1 — uniform ε-optimal strategies with stationary public memory of O(log n) states, with high probability and almost surely
-- statement:
--   **Theorem 1** (p. 8, PDF 9-10). Let $\Gamma=\langle Z,I,J,r,q\rangle$ be any finite stochastic game (arbitrary real payoff). There is $C>0$ such that for every $\varepsilon>0$ there exist a memory process $(m_t)$ with stationary probabilistic memory updating ($m_1=0$), an $(m_t)$-based strategy $\sigma$ of Player 1 with time-independent action selection, and constants $K_\varepsilon>0$ with $K_\varepsilon\le C/\varepsilon$ for $\varepsilon<1$ (i.e. $K_\varepsilon=O(1/\varepsilon)$) and $n_\varepsilon>0$, such that for every $(\overline m_t)$-based strategy $\tau$ of Player 2 and every initial state $z_1$:
--
--   - (a) $\gamma_n(\sigma,\tau)=E_{\sigma,\tau}\bar r_n\ge v(z_1)-\varepsilon$ for all $n\ge n_\varepsilon$; (3)
--   - (b) $P_{\sigma,\tau}(\max_{t\le n}m_t\ge K_\varepsilon\ln n)\le n^{-2}$ for every $n\ge1$; (4)
--   - (c) $\limsup_{n\to\infty}\max_{t\le n}m_t/\ln n\le K_\varepsilon$ almost surely under $P_{\sigma,\tau}$; (5)
--   - (d) $P_{\sigma,\tau}(\exists n\ge1:\ m_n>n_\varepsilon+K_\varepsilon\ln n)<\varepsilon$. (6)
--
--   Here $v(z)=\lim_{\lambda\to0+}v_\lambda(z)$.
--
--   Differences from the source:
--   - generalization: the initial state z_1 of the game, fixed → ∀ z₁, quantified after σ, K_ε and n_ε; reason: the construction and n_ε = 72/(ε²λ(M)) do not depend on z_1; fixing z₁ gives the printed claim
--   - reading: K_ε = O(1/ε) → ∃ C > 0 (after Γ, before ε) with K_ε ≤ C/ε whenever ε < 1; reason: O(1/ε) as ε → 0+, with C allowed to depend on Γ by the printed order "Let Γ … For every ε > 0 … constants K_ε = O(1/ε)"
--   - reading: memory process: law of m_{t+1} is σ_m(t, m_t, i_t, j_t, z_{t+1}), m_1 = 0 (PDF 8) → σm reads (m_t, i_t, j_t, z_{t+1}) only (not z_t), with m₁ = 0; reason: the paper's definition taken literally; Section 4's process reads z_t, which the paper says can be encoded into the memory (PDF 8); the strict reading is the stronger statement and is flagged for the moderator
--   - reading: (m̄_t)-based strategy τ of Player 2 → any map from public histories (z_1, m_1, i_1, j_1, …, z_t, m_t) to Δ(J); reason: the overline on the rendered page (PDF 9, 12) means the whole public history; the class contains every (t, z_t, m_t)-based strategy
--   - reading: log in (4)-(6) → Real.log (natural logarithm); reason: Lemma 1, which proves (4), and Corollary 1 use ln
--   - encoding: (4) for n (unrestricted) → every n ≥ 1; reason: log 0 and 0^{−2} are undefined
--   - encoding: lim sup_{n→∞} (max_{t≤n} m_t)/log n ≤ K_ε → limsup in EReal of the real sequence; reason: the sequence need not be bounded above, so the extended-real lim sup is the printed one (a real limsup would be junk)
--   - encoding: ∃ n in (6) → ∃ n ≥ 1; reason: stages are numbered from 1
--   - encoding: constant K_ε → 0 < K_ε; reason: forced by (b): with K_ε ≤ 0 the event of (4) at n = 2 is sure, and 1 > 1/4
--   - reading: v_λ, the value of the λ-discounted game (Shapley [29]) → discValue: the fixed point of the Shapley operator (local matrix-game values, published IsMatVal); reason: Shapley [29], the paper's citation for v_λ: for 0 < λ ≤ 1 the value is the unique fixed point (published shapley_fixed_point)
--   - encoding: v(z) = lim_{λ→0+} v_λ(z) → limUnder (𝓝[>] 0) (fun λ => v_λ z); reason: the limit exists by Bewley-Kohlberg [4], so limUnder is that limit
--   - encoding: P_{σ,τ} on plays and memory sequences → Ionescu-Tulcea trajectory measure (Kernel.trajMeasure) on ℕ → Z × Mem × I × J, coordinate t−1 holding stage t; reason: same law: actions drawn independently given the public history, then z_{t+1} ~ p, then m_{t+1} ~ σ_m
--   - encoding: finite state and action sets Z, I, J → Fintype with Nonempty Z, I, J; reason: a game has a state and actions for both players; mixed actions in Δ(I) exist only for nonempty I
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Theorem 1, p. 8 (PDF 9-10)

import Mathlib
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Filter

namespace StochGameMemory

/-- **Theorem 1** (arXiv:2505.02623v1, p. 8-9, PDF 9-10). In every finite stochastic game `Γ`
there is a constant `C > 0` such that for every `ε > 0` there exist a stationary memory process
`σm` (with `m_1 = 0`), a time-independent `(m_t)`-based action rule `σα` of Player 1 and
constants `K_ε, n_ε > 0` with `K_ε ≤ C/ε` when `ε < 1` (i.e. `K_ε = O(1/ε)`), such that for every
`(m̄_t)`-based strategy `τ` of Player 2 and every initial state `z₁`, under `P = P^{z₁}_{σ,τ}`:
(a) `γ_n ≥ v(z₁) − ε` for all `n ≥ n_ε`; (b) `P(max_{t≤n} m_t ≥ K_ε ln n) ≤ n^{-2}` for every
`n ≥ 1`; (c) almost surely `limsup_n (max_{t≤n} m_t)/ln n ≤ K_ε`; (d)
`P(∃ n ≥ 1, m_n > n_ε + K_ε ln n) < ε`. -/
theorem theorem_1_log_public_memory_uniform_eps_optimal
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σm : StationaryMemoryProcess Z I J ℕ) (σα : StationaryMemStrategy Z I ℕ) (K nε : ℝ),
        0 < K ∧ 0 < nε ∧ (ε < 1 → K ≤ C / ε) ∧
        ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z),
          -- (a) uniform ε-optimality, inequality (3)
          (∀ n : ℕ, nε ≤ n →
            Γ.limValue z₁ - ε ≤
              gammaN Γ (Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁) n) ∧
          -- (b) high-probability memory bound (4)
          (∀ n : ℕ, 1 ≤ n →
            Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁
                {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} ≤
              ENNReal.ofReal (1 / (n : ℝ) ^ 2)) ∧
          -- (c) almost-sure asymptotic memory bound (5)
          (∀ᵐ ω ∂(Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁),
            limsup (fun n : ℕ => (((maxMem ω n : ℝ) / Real.log n : ℝ) : EReal)) atTop ≤
              (K : EReal)) ∧
          -- (d) high-probability uniform bound (6)
          Γ.strictPlayMeasure 0 σm.toProcess σα.toStrategy τ z₁
              {ω | ∃ n : ℕ, 1 ≤ n ∧ nε + K * Real.log n < ((memAt ω n : ℕ) : ℝ)} <
            ENNReal.ofReal ε := by sorry

end StochGameMemory
