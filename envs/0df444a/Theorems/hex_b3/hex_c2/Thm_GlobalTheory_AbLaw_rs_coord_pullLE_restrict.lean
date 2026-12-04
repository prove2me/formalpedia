-- Prove2me | Theorems.hex_b3.hex_c2.Thm_GlobalTheory_AbLaw_rs_coord_pullLE_restrict
-- name    : GlobalTheory.AbLaw.rs_coord_pullLE_restrict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:44.696151+00:00
-- url     : https://prove2.me/theorems/b3c2341a-2d3c-5133-8d37-9d624de99f89
-- title:
--   Ab Law: rs coord pull LE restrict
-- statement:
--   The Ab Law construction uses the rs coord pull LE restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankCechLBHomologyExtProd.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankCechLBHomologyExtProd.lean#L26-L32

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RangeRestrictCompSubtypeOfOrthogonalOfNe
import Definitions.hex_d0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineOpenBiInfOfLe
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Definitions.hex_ac.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProd
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.AbLaw

theorem GlobalTheory.AbLaw.rs_coord_pullLE_restrict {Y Z : Scheme.{0}} {M : LB Y} (p : Z ⟶ Y) {V V' : Y.Opens}
    {O O' B B' : Z.Opens} (h : V' ≤ V) (hO : O' ≤ O) (e : O ≤ p ⁻¹ᵁ V) (e' : O' ≤ p ⁻¹ᵁ V')
    (a : SecOn M V) (j : (M.pull p).ι) (h₁ : B' ≤ O' ⊓ (M.pull p).U j)
    (h₂ : B ≤ O ⊓ (M.pull p).U j) (h₃ : B' ≤ B) :
    rs Z h₁ (GlobalTheory.LB.coord (SecOn.pullLE M p V' O' e' (SecOn.restrict M h a)) j) =
      rs Z h₃ (rs Z h₂ (GlobalTheory.LB.coord (SecOn.pullLE M p V O e a) j)) := by sorry
