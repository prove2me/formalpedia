-- Prove2me | Theorems.hex_6b.hex_68.Thm_PairwiseQHT_proposition_5
-- name    : PairwiseQHT.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:13.737176+00:00
-- url     : https://prove2.me/theorems/6b6885e5-65ea-549c-91d1-b573cd119e3f
-- title:
--   Proposition 5 — trace-class extension: Err★ of the truncations Π^m A_i Π^m converges to Err★(A_1, …, A_N)
-- statement:
--   Let $H$ be a separable infinite-dimensional complex Hilbert space with orthonormal basis $(|k\rangle)_{k\in\mathbb N}$ and $\Pi^m=\sum_{k=0}^m|k\rangle\langle k|$. For positive trace-class operators $A_1,\dots,A_N$ let $A_i^{(m)}=\Pi^mA_i\Pi^m$. Then
--   $$\lim_{m\to\infty}\mathrm{Err}^\star\big(A_1^{(m)},\dots,A_N^{(m)}\big)=\mathrm{Err}^\star(A_1,\dots,A_N).$$
--
--   Differences from the source:
--   - encoding: orthonormal basis {|k⟩}_{k=1}^∞ with Π^m = Σ_{k=0}^m |k⟩⟨k| → a Hilbert basis b indexed by ℕ (from 0) and Π^m = Σ_{k=0}^m ⟨b_k, ·⟩ b_k; reason: the printed index ranges disagree (1 vs 0); a shift of the index does not change the limit, and a basis indexed by ℕ is exactly a separable infinite-dimensional space
--   - reading: "a finite collection of trace-class operators (A_i)_i" → A_i positive (0 ≤ A_i) and trace class; reason: Err★ is defined in (2) for A_i = p_iρ_i ≥ 0 and Appendix C (p. 8) assumes "every A_i ≥ 0 be a trace-class operator"; for non-self-adjoint A_i the objective is not real
--   - encoding: Tr of positive-operator products (real numbers) → real part of the basis-sum trace tr = basisOperatorTrace (published module QAlgorithms_Papers_Independent_Next46_P02); reason: the traces are real; same values
--   - encoding: Err★ := min over POVMs (Eq. (2)), Err★(X, Y) := min over tests 0 ≤ Π ≤ 1 (Eq. (1)) → errOpt = infimum over POVMs (Σ M_i = 1, M_i ≥ 0); errBin X Y = errOpt ![X, Y]; reason: the minimum is attained, so the value is the same; Eq. (1) is the N = 2 case of Eq. (2) with the POVM {1 − Π, Π}
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Proposition 5, p. 5

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors

open QAlgorithms.Papers.Independent.Next46.P02
open Filter Topology
open scoped ComplexOrder

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Proposition 5 (trace-class extension), p. 5: in a separable
infinite-dimensional Hilbert space with orthonormal basis `(|k⟩)_{k ∈ ℕ}` and cutoff projectors
`Π^m = Σ_{k=0}^m |k⟩⟨k|`, for positive trace-class `A_1, …, A_N`,
`lim_{m→∞} Err★(Π^m A_1 Π^m, …, Π^m A_N Π^m) = Err★(A_1, …, A_N)`. -/
theorem proposition_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {N : ℕ} (A : Fin N → H →L[ℂ] H)
    (hA : ∀ i, 0 ≤ A i) (htc : ∀ i, IsModulusTraceClass (A i)) :
    Tendsto (fun m : ℕ => errOpt (fun i => cutoffProj b m * A i * cutoffProj b m)) atTop
      (𝓝 (errOpt A)) := by sorry
