-- Prove2me | Theorems.hex_7b.hex_3b.Thm_QNonlinSingle_theorem_S1
-- name    : QNonlinSingle.theorem_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:18.027973+00:00
-- url     : https://prove2.me/theorems/7b3b8417-169b-55d4-9726-6a2d00c068ee
-- title:
--   Theorem S1 — CBNE estimates p_2, …, p_t with a unitary 2t-design
-- statement:
--   For every constant integer $t>1$ and failure probability $\delta\in(0,1)$ there are constants $c_1,c_2>0$ (depending only on $t$ and $\delta$) such that for every $d=2^n$, state $\rho$, accuracy $0<\epsilon<1$ and unitary $2t$-design $\mathcal E$, Algorithm S1 with $N_U=\lceil\max\{1,c_1/(d\epsilon^2)\}\rceil$ and any $N_M\ge c_2\min\{d^{1-1/t}/\epsilon^{2/t},d\}$ returns, with probability at least $1-\delta$, estimates satisfying $|\hat p_k-p_k|\le\epsilon$ simultaneously for all $k=2,\dots,t$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - reading: 'with high probability', constants c_i > 0 independent of d, ϵ, 𝔅 (or O) → ∀ δ ∈ (0,1) ∃ constants depending only on t and δ, chosen before n, ρ, O, ϵ, the ensemble and N_U, N_M; the joint event that every listed estimate is ϵ-accurate has probability ≥ 1 − δ; reason: each proof starts 'Let 0 < δ < 1 be a constant' and bounds the joint failure by a union bound (SM pp. 6, 14, 25)
--   - encoding: N_U = max{1, c₁/(dϵ²)} (a real number) → N_U = ⌈max{1, c₁/(dϵ²)}⌉₊ (Nat.ceil); reason: the number of settings is an integer; the ceiling is the smallest admissible integer
--   - encoding: ℰ forms a unitary 2t-design: Φ_ℰ = Φ_H for the 2t-fold twirl (S7) → IsHaarProb μH ∧ IsExactDesign μH ν (2t) (published: equal moment operators E[U^{⊗2t} ⊗ Ū^{⊗2t}]); for the protocol law also [IsProbabilityMeasure ν]; reason: the moment operator determines the twirl channel and conversely; the instance only lets Lean form the product law of the N_U draws and repeats the probability clause of IsExactDesign
--   - encoding: U_s i.i.d. from ℰ; given U_s, N_M outcomes i.i.d. with Born probabilities ⟨b|U_sρU_s†|b⟩ → cbneLaw ν ρ N_U N_M: Σ over outcome arrays of (Π_s ν)-densities Π_{s,i} Pr_ρ(b_{s,i}|U_s); the probability of the success set; reason: the measure is exactly the law of (U_s, b_{s,i}) described in Algorithm 1 and SM p. 3
-- source:
--   arXiv:2605.09958v2, Theorem S1, SM p. 6 (PDF 16)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Theorem S1, SM p. 6 (PDF 16): for every constant integer `t > 1` and
failure probability `δ ∈ (0,1)` there are constants `c₁, c₂ > 0` (depending only on `t`, `δ`)
such that Algorithm S1 with a unitary `2t`-design, `N_U = ⌈max{1, c₁/(dϵ²)}⌉` and
`N_M ≥ c₂ min{d^{1−1/t}/ϵ^{2/t}, d}` returns, with probability at least `1 − δ`, estimates with
`|p̂_k − p_k| ≤ ϵ` for all `k = 2, …, t`, for every `d = 2^n`, state `ρ` and `ϵ ∈ (0,1)`. -/
theorem theorem_S1 (t : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ε : ℝ) (μH ν : Measure (U (2 ^ n))) [IsProbabilityMeasure ν]
        (NU NM : ℕ),
        IsDensity ρ → 0 < ε → ε < 1 → IsHaarProb μH → IsExactDesign μH ν (2 * t) →
        NU = ⌈max 1 (c₁ / ((2 ^ n : ℝ) * ε ^ 2))⌉₊ →
        c₂ * min ((2 ^ n : ℝ) ^ (1 - 1 / (t : ℝ)) / ε ^ (2 / (t : ℝ))) (2 ^ n : ℝ) ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
          cbneLaw ν ρ NU NM {ω | ∀ k ∈ Finset.Icc 2 t, |pHat ω k - moment ρ k| ≤ ε} := by sorry

end QNonlinSingle
