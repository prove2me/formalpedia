-- Prove2me | Theorems.hex_68.hex_43.Thm_P2M_GlobalTheory_UT_CoefField_gs___df81fc30ac2d
-- name    : P2M_GlobalTheory_UT_CoefField_gs___df81fc30ac2d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:28.895519+00:00
-- url     : https://prove2.me/theorems/6843f7df-d246-425c-a9c3-aa20a153a92b
-- title:
--   P2 M Global Theory UT Coef Field gs   df81fc30ac2d: P2 M Global Theory UT Coef Field gs   df81fc30ac2d
-- statement:
--   The P2 M Global Theory UT Coef Field gs   df81fc30ac2d construction uses the P2 M Global Theory UT Coef Field gs   df81fc30ac2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAdjoin.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAdjoin.lean#L39-L43

import Mathlib
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_dd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdjoin
import Theorems.hex_8f.hex_04.Thm_P2M_GlobalTheory_UT_CoefVal_gs___4fab1fcea1d3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.CoefField
open TWM TWO CoefBasic
variable (R : Type) [CommRing R] [IsDomain R] (E F : Type) [Field E] [Field F] [Algebra (FractionRing R) E]
  [Algebra (FractionRing R) F] [Algebra E F] [IsScalarTower (FractionRing R) E F] {X : Scheme.{0}} {L : LB X}
omit [IsDomain R]

theorem P2M_GlobalTheory_UT_CoefField_gs___df81fc30ac2d (z : (TF (R := R) F).left) (a : Γ(Spec (CommRingCat.of E), ⊤)) :
    gs (ιE R E F).left z ⊤ a = cst F z (algebraMap E F ((Scheme.ΓSpecIso (CommRingCat.of E)).hom.hom a)) := by sorry

alias «GlobalTheory».«UT».«CoefField».«gs_ι» := P2M_GlobalTheory_UT_CoefField_gs___df81fc30ac2d
