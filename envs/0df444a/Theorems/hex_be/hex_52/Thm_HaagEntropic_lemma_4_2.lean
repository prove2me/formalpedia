-- Prove2me | Theorems.hex_be.hex_52.Thm_HaagEntropic_lemma_4_2
-- name    : HaagEntropic.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:20.119574+00:00
-- url     : https://prove2.me/theorems/be521223-a80f-5547-ac94-03dc565b94fb
-- title:
--   Lemma 4.2 — $\lim_n I(D_m:C_n\mid A_{m,n})_\Omega=H(D_m\mid A_{m,\infty})_\Omega+H(D_m\mid B_{m,\infty})_\Omega$
-- statement:
--   Under the assumptions of Theorem 4.1, for every unit vector $\Omega$ and each $m$,
--   $$\lim_{n\to\infty}I(D_m:C_n\mid A_{m,n})_\Omega=H(D_m\mid A_{m,\infty})_\Omega+H(D_m\mid B_{m,\infty})_\Omega,$$
--   with $A_{m,\infty}=A_m'\cap A$, $B_{m,\infty}=B_m'\cap B$ and the conditional entropy of Eq. (23). The limit is taken in $\overline{\mathbb R}$.
--
--   Differences from the source:
--   - reading: finite-dimensional matrix algebras A_n, B_n (p. 10; 'finite matrix algebras', p. 2) → unital *-subalgebras of B(H) spanned by a system of k × k matrix units e_ij (k ≥ 1, linearly independent) with Σ_i e_ii = 1 (full matrix algebras M_k(ℂ), k ≥ 1; this forces H ≠ 0); reason: the paper treats A_n, D_n, A_{m,n} as finite type I factors (pp. 3, 10) and uses that A_m is a factor in (30), (38); unital because A_n ⊂ A is approximating B(H) with A ∨ B = B(H)
--   - encoding: commuting von Neumann algebras A = ⋁_n A_n, B = ⋁_n B_n with A ∨ B = B(H) → every A_m commutes with every B_n, A := (⋃_n A_n)″, B := (⋃_n B_n)″, and the commutant of ⋃A_n ∪ ⋃B_n is ℂ1; reason: A and B commute iff their generators do; A ∨ B = B(H) iff (A ∪ B)′ = ℂ1 by the double commutant theorem; same instances
--   - encoding: S(X)_Ω, the von Neumann entropy of the reduced state on the type I factor X → vnEntropy: infimum over maximal orthogonal families {e} of minimal projections of X of Σ_e η(⟨Ω, e Ω⟩), η(t) = −t log t, natural log; for finite factors converted to ℝ; reason: the Shannon entropy of the diagonal of ρ in an orthonormal basis is ≥ S(ρ) with equality in an eigenbasis; the value is S(ρ) on every type I factor and finite (≤ log k) on finite ones
--   - encoding: D_m ∨ X ≅ D_m ⊗ X for X ⊆ C_m (Tr ⊗ ω_X, ω_{D_m} ⊗ ω_X, id ⊗ α) → explicit formulas through matrix units e_ij of D_m: y = Σ e_ij x_ij with x_ij = Σ_k e_ki y e_jk ∈ D_m′; reason: this is the identification D_m ∨ D_m′ ≅ D_m ⊗ D_m′ the paper uses; the formulas do not depend on the matrix units
--   - encoding: Araki relative entropy D(·‖·) of normal positive functionals [74, 75] → HollandsSanders.CFTBound.relEntropy (Kosaki's variational formula, natural log, EReal values in (−∞, +∞]) on the algebra as a set of operators; reason: Kosaki's formula equals Araki's relative entropy for every pair of positive normal functionals, faithful or not, normalized or not; same values
--   - encoding: limit of real numbers equal to a sum of conditional entropies → Tendsto in EReal of the real CMI to the EReal sum; reason: the conditional entropies are EReal-valued in the definition; the paper's identity is the same limit
--   - encoding: the global state Ω (a pure state of B(H)) → a unit vector Ω ∈ H; reason: pure normal states of B(H) are vector states
-- source:
--   arXiv:2609.13550v2, Lemma 4.2, p. 10 (PDF page 10)

import Mathlib
import Definitions.hex_9d.hex_ab.Def_HaagEntropic_Setting

/-!
Lemma 4.2 of Liu and van Luijk, arXiv:2609.13550v2, p. 10.
-/

namespace HaagEntropic

open Filter Topology

/-- Lemma 4.2 (p. 10, Eq. (34)): under the assumptions of Theorem 4.1, for every unit vector `Ω`
and every `m`, `lim_{n → ∞} I(D_m : C_n | A_{m,n})_Ω = H(D_m | A_{m,∞})_Ω + H(D_m | B_{m,∞})_Ω`
(the limit taken in `EReal`). -/
theorem lemma_4_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hAB : IsHaagSetting A B)
    (Ω : H) (hΩ : ‖Ω‖ = 1) (m : ℕ) :
    Tendsto (fun n => ((cmi A B m n Ω : ℝ) : EReal)) atTop
      (𝓝 (condEntropy (Dn A B m) (Ami A m) Ω + condEntropy (Dn A B m) (Ami B m) Ω)) := by sorry

end HaagEntropic
