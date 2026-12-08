-- Prove2me | Theorems.hex_b3.hex_b1.Thm_HaagEntropic_eq_46
-- name    : HaagEntropic.eq_46
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:17.539491+00:00
-- url     : https://prove2.me/theorems/b3b1f17b-14b7-58ee-a80e-c7d66bb6cd1c
-- title:
--   Eq. (46) — approximate recovery for $A_{m,\infty}\subset\hat A_{m,\infty}$
-- statement:
--   In the setting of Section 4, for a unit vector $\Omega$ and each $m$, let $\alpha_m:\hat A_{m,\infty}\to A_{m,\infty}$ be the modified Petz dual map (A.3) of the inclusion $A_{m,\infty}\subset\hat A_{m,\infty}$ with respect to $\omega|_{\hat A_{m,\infty}}$. Then $\alpha_m$ is a normal subunital completely positive map with $\alpha_m(1)=\operatorname{supp}(\omega_{A_{m,\infty}})$, and
--   $$I(D_m:\hat A_{m,\infty})_\Omega-I(D_m:A_{m,\infty})_\Omega\ \ge\ \tfrac14\,\big\|\omega_{D_m\vee\hat A_{m,\infty}}-\omega_{D_m\vee A_{m,\infty}}\circ(\mathrm{id}_{D_m}\otimes\alpha_m)\big\|^2,$$
--   the norm being that of functionals on $D_m\vee\hat A_{m,\infty}$.
--
--   Differences from the source:
--   - reading: finite-dimensional matrix algebras A_n, B_n (p. 10; 'finite matrix algebras', p. 2) → unital *-subalgebras of B(H) spanned by a system of k × k matrix units e_ij (k ≥ 1, linearly independent) with Σ_i e_ii = 1 (full matrix algebras M_k(ℂ), k ≥ 1; this forces H ≠ 0); reason: the paper treats A_n, D_n, A_{m,n} as finite type I factors (pp. 3, 10) and uses that A_m is a factor in (30), (38); unital because A_n ⊂ A is approximating B(H) with A ∨ B = B(H)
--   - encoding: commuting von Neumann algebras A = ⋁_n A_n, B = ⋁_n B_n with A ∨ B = B(H) → every A_m commutes with every B_n, A := (⋃_n A_n)″, B := (⋃_n B_n)″, and the commutant of ⋃A_n ∪ ⋃B_n is ℂ1; reason: A and B commute iff their generators do; A ∨ B = B(H) iff (A ∪ B)′ = ℂ1 by the double commutant theorem; same instances
--   - encoding: D_m ∨ X ≅ D_m ⊗ X for X ⊆ C_m (Tr ⊗ ω_X, ω_{D_m} ⊗ ω_X, id ⊗ α) → explicit formulas through matrix units e_ij of D_m: y = Σ e_ij x_ij with x_ij = Σ_k e_ki y e_jk ∈ D_m′; reason: this is the identification D_m ∨ D_m′ ≅ D_m ⊗ D_m′ the paper uses; the formulas do not depend on the matrix units
--   - encoding: Araki relative entropy D(·‖·) of normal positive functionals [74, 75] → HollandsSanders.CFTBound.relEntropy (Kosaki's variational formula, natural log, EReal values in (−∞, +∞]) on the algebra as a set of operators; reason: Kosaki's formula equals Araki's relative entropy for every pair of positive normal functionals, faithful or not, normalized or not; same values
--   - encoding: the modified Petz dual map α_m of (A.3) → any α satisfying IsPetzAppendixMap A_{m,∞} Â_{m,∞} ω_Ω; reason: transcription of the cited definition (see Lemma A.1)
--   - encoding: subunital → α_m(1) = supp(ω_{A_{m,∞}}); reason: a projection is ≤ 1, so this states subunitality
--   - encoding: (1/4)‖·‖² in ℝ and the inequality in ℝ → ℝ≥0∞ norm squared cast to EReal, inequality in EReal; reason: the mutual informations are finite (D_m finite dimensional, p. 12)
-- source:
--   arXiv:2609.13550v2, Eqs. (45)-(46), p. 12 (PDF page 12)

import Mathlib
import Definitions.hex_a2.hex_ea.Def_HaagEntropic_Operators
import Definitions.hex_b2.hex_f3.Def_HaagEntropic_Petz
import Definitions.hex_9d.hex_ab.Def_HaagEntropic_Setting

/-!
Eq. (46) of Liu and van Luijk, arXiv:2609.13550v2, p. 12.
-/

namespace HaagEntropic

open HollandsSanders.CFTBound

/-- Eqs. (45)-(46) (p. 12): in the setting of Section 4, for a unit vector `Ω` and every `m`, let
`α_m : Â_{m,∞} → A_{m,∞}` be the modified Petz dual map (A.3) of the inclusion
`A_{m,∞} ⊆ Â_{m,∞}` with respect to `ω|_{Â_{m,∞}}`. Then `α_m` is a normal completely positive
map with `α_m(1) = supp(ω_{A_{m,∞}})` (hence subunital), and
`I(D_m : Â_{m,∞})_Ω − I(D_m : A_{m,∞})_Ω ≥ ¼ ‖ω_{D_m ∨ Â_{m,∞}} − ω_{D_m ∨ A_{m,∞}} ∘ (id_{D_m} ⊗ α_m)‖²`,
the norm being that of functionals on `D_m ∨ Â_{m,∞}`. -/
theorem eq_46 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hAB : IsHaagSetting A B)
    (Ω : H) (hΩ : ‖Ω‖ = 1) (m : ℕ) (α : (H →L[ℂ] H) → (H →L[ℂ] H))
    (hα : IsPetzAppendixMap (Ami A m) (Ahatmi A B m) (vecState Ω) α) :
    IsNormalMap (Ahatmi A B m) (Ami A m) α ∧ IsCPOn (Ahatmi A B m) α ∧
      α 1 = supp (Ami A m) (vecState Ω) ∧
      ((1 / 4 : ℝ) : EReal) *
          ((funcNorm (gen (Dn A B m ∪ Ahatmi A B m) : Set (H →L[ℂ] H))
            (fun y => vecState Ω y - vecState Ω (idTensor (Dn A B m) α y)) ^ 2 : ENNReal) : EReal) ≤
        mutualInfo (Dn A B m) (Ahatmi A B m) Ω - mutualInfo (Dn A B m) (Ami A m) Ω := by sorry

end HaagEntropic
