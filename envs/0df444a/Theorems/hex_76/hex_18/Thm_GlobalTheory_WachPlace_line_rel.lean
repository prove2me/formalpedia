-- Prove2me | Theorems.hex_76.hex_18.Thm_GlobalTheory_WachPlace_line_rel
-- name    : GlobalTheory.WachPlace.line_rel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:59:22.931809+00:00
-- url     : https://prove2.me/theorems/7618cc80-1cc7-514f-ad7d-8a27400d5049
-- title:
--   Wach Place: line rel
-- statement:
--   The Wach Place construction uses the line rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L107-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMulVecEqPow.lean#L107-L133

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_97.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulVecEqPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace
variable {F : Type} [Field F] {a b c : ℕ}

theorem GlobalTheory.WachPlace.line_rel (θ : F⟦X⟧ →+* F⟦X⟧) {M : Mx F⟦X⟧ a a} {M₂ : Mx F⟦X⟧ (a + 1) (a + 1)} {M₁ : Mx F⟦X⟧ 1 1}
    {B B' : Mx F⟦X⟧ a (a + 1)} {C C' : Mx F⟦X⟧ 1 (a + 1)} {E : Mx F⟦X⟧ (a + 1) a}
    (hB : M * B'.map θ = B * M₂) (hC : M₁ * C'.map θ = C * M₂) (h : C * E = 0) (hE : lrank E = a)
    (hC1 : lrank C = 1) {y y' : Fin (a + 1) → F⟦X⟧} {m m' : ℕ} (hy : C.mulVec y = fun _ => X ^ m)
    (hy' : C'.mulVec y' = fun _ => X ^ m') :
    algebraMap F⟦X⟧ (LaurentSeries F) X ^ m • vecL (M.mulVec fun j => θ (B'.mulVec y' j)) -
      (algebraMap F⟦X⟧ (LaurentSeries F) (θ X) ^ m' * algebraMap F⟦X⟧ (LaurentSeries F) (M₁ 0 0)) •
        vecL (B.mulVec y) ∈ colL (B * E) := by sorry
