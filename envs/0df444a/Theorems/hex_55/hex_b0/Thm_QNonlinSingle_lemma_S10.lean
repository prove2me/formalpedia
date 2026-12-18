-- Prove2me | Theorems.hex_55.hex_b0.Thm_QNonlinSingle_lemma_S10
-- name    : QNonlinSingle.lemma_S10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:32.089589+00:00
-- url     : https://prove2.me/theorems/55b0c0b1-d8ce-529b-af34-f3fa087551bd
-- title:
--   Lemma S10 — Steps 11–12 of Algorithm 1 propagate errors linearly
-- statement:
--   For every integer $t\ge1$ there is $C_t>0$ such that for every $d=2^n$, state $\rho$, Hermitian $O$ with $\|O\|\le1$, $0<\eta<1$ and reals $\hat p_k$ ($k=2..t$, with $\hat p_1=1$) and $\hat\xi^{O_0}_k$ ($k=1..t$) with $|\hat p_k-p_k|\le\eta$ and $|\hat\xi^{O_0}_k-\xi^{O_0}_k|\le\eta$, the quantities of Steps 11–12 of Algorithm 1, $\hat o^{(0)}_k$ (sequential inversion of (6) with $\operatorname{tr}O_0=0$) and $\hat o_k=\hat o^{(0)}_k+\operatorname{tr}(O)\hat p_k/d$, satisfy $|\hat o^{(0)}_k-\operatorname{tr}(O_0\rho^k)|\le C_t\eta$ and $|\hat o_k-\operatorname{tr}(O\rho^k)|\le C_t\eta$ for $k=1,\dots,t$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - reading: the errors of ô^{(0)}_k, ô_k = O(·) for a constant integer k independent of d → ∃ C > 0 depending only on the order, ∀ d = 2^n, ρ, N_M (and O): ≤ C · (·); reason: the O(·) constants in the proofs depend only on k; small d is absorbed into C
--   - encoding: Step 11 substitutes the estimates into (6) and solves; Step 12 sets p̂_1 = 1 → ô^{(0)} = invXi 0 p̃ ξ̂ (the recursion (S77)) with p̃_1 = 1 and p̃_k = p̂_k otherwise; reason: (S77) is the paper's solved form of (6); p̂_1 = 1 is Step 12
-- source:
--   arXiv:2605.09958v2, Lemma S10, SM p. 14 (PDF 24)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S10, SM p. 14 (PDF 24): for `t ≥ 1` and Hermitian `O` with
`‖O‖ ≤ 1`, if `|p̂_k − p_k| ≤ η` (`k = 2, …, t`) and `|ξ̂^{O₀}_k − ξ^{O₀}_k| ≤ η`
(`k = 1, …, t`), then Steps 11–12 of Algorithm 1 (with `p̂_1 = 1`) give
`|ô^{(0)}_k − tr(O₀ρ^k)| = O(η)` and `|ô_k − tr(Oρ^k)| = O(η)` for `k = 1, …, t`. -/
theorem lemma_S10 (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (η : ℝ) (ph ξh : ℕ → ℝ),
      IsDensity ρ → O.IsHermitian → opNorm O ≤ 1 → 0 < η → η < 1 →
      (∀ k ∈ Finset.Icc 2 t, |ph k - moment ρ k| ≤ η) →
      (∀ k ∈ Finset.Icc 1 t, |ξh k - xi ρ (traceless O) k| ≤ η) →
      let pfull : ℕ → ℝ := fun k => if k = 1 then 1 else ph k
      ∀ k ∈ Finset.Icc 1 t,
        |invXi 0 pfull ξh k - obsMoment (traceless O) ρ k| ≤ C * η ∧
        |invXi 0 pfull ξh k + O.trace.re * pfull k / (2 ^ n : ℝ) - obsMoment O ρ k| ≤ C * η := by sorry

end QNonlinSingle
