-- Prove2me | Theorems.hex_a9.hex_80.Thm_QNonlinSingle_proposition_1
-- name    : QNonlinSingle.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:39.423045+00:00
-- url     : https://prove2.me/theorems/a9801784-8505-565b-9178-c4691f43cf1a
-- title:
--   Proposition 1 — moment estimation with a (c₃ϵ²)-approximate 2t-design
-- statement:
--   For every constant integer $t>1$ and $\delta\in(0,1)$ there are $c_1,c_2,c_3>0$ (depending only on $t,\delta$) such that for every $d=2^n$, state $\rho$, $0<\epsilon<1$ and every $(c_3\epsilon^2)$-approximate unitary $2t$-design, Algorithm S1 with $N_U=\lceil\max\{1,c_1/(d\epsilon^2)\}\rceil$ and any $N_M\ge c_2\min\{d^{1-1/t}/\epsilon^{2/t},d\}$ returns, with probability at least $1-\delta$, estimates with $|\hat p_k-p_k|\le\epsilon$ for all $k=2,\dots,t$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - reading: 'with high probability', constants c_i > 0 independent of d, ϵ, 𝔅 (or O) → ∀ δ ∈ (0,1) ∃ constants depending only on t and δ, chosen before n, ρ, O, ϵ, the ensemble and N_U, N_M; the joint event that every listed estimate is ϵ-accurate has probability ≥ 1 − δ; reason: each proof starts 'Let 0 < δ < 1 be a constant' and bounds the joint failure by a union bound (SM pp. 6, 14, 25)
--   - encoding: N_U = max{1, c₁/(dϵ²)} (a real number) → N_U = ⌈max{1, c₁/(dϵ²)}⌉₊ (Nat.ceil); reason: the number of settings is an integer; the ceiling is the smallest admissible integer
--   - encoding: (c₃ϵ²)-approximate 2t-design (S8) → IsHaarProb μH ∧ IsApproxDesign μH ν (2t) (c₃ϵ²), plus [IsProbabilityMeasure ν]; reason: Choi's theorem; the instance lets Lean form the product law
--   - encoding: U_s i.i.d. from ℰ; given U_s, N_M outcomes i.i.d. with Born probabilities ⟨b|U_sρU_s†|b⟩ → cbneLaw ν ρ N_U N_M: Σ over outcome arrays of (Π_s ν)-densities Π_{s,i} Pr_ρ(b_{s,i}|U_s); the probability of the success set; reason: the measure is exactly the law of (U_s, b_{s,i}) described in Algorithm 1 and SM p. 3
-- source:
--   arXiv:2605.09958v2, Proposition 1, p. 6

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Proposition 1, p. 6 (restated as Proposition S1, SM p. 9): for every
constant integer `t > 1` and `δ ∈ (0,1)` there are `c₁, c₂, c₃ > 0` (depending only on `t`, `δ`)
such that with a `(c₃ϵ²)`-approximate unitary `2t`-design, `N_U = ⌈max{1, c₁/(dϵ²)}⌉` and
`N_M ≥ c₂ min{d^{1−1/t}/ϵ^{2/t}, d}`, Algorithm S1 returns with probability at least `1 − δ`
estimates with `|p̂_k − p_k| ≤ ϵ` for all `k = 2, …, t`. -/
theorem proposition_1 (t : ℕ) (ht : 2 ≤ t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ε : ℝ) (μH ν : Measure (U (2 ^ n))) [IsProbabilityMeasure ν]
        (NU NM : ℕ),
        IsDensity ρ → 0 < ε → ε < 1 → IsHaarProb μH →
        IsApproxDesign μH ν (2 * t) (c₃ * ε ^ 2) →
        NU = ⌈max 1 (c₁ / ((2 ^ n : ℝ) * ε ^ 2))⌉₊ →
        c₂ * min ((2 ^ n : ℝ) ^ (1 - 1 / (t : ℝ)) / ε ^ (2 / (t : ℝ))) (2 ^ n : ℝ) ≤ (NM : ℝ) →
        ENNReal.ofReal (1 - δ) ≤
          cbneLaw ν ρ NU NM {ω | ∀ k ∈ Finset.Icc 2 t, |pHat ω k - moment ρ k| ≤ ε} := by sorry

end QNonlinSingle
