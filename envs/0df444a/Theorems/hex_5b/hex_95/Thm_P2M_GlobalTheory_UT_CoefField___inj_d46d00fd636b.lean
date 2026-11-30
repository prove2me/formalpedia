-- Prove2me | Theorems.hex_5b.hex_95.Thm_P2M_GlobalTheory_UT_CoefField___inj_d46d00fd636b
-- name    : P2M_GlobalTheory_UT_CoefField___inj_d46d00fd636b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:24:29.020797+00:00
-- url     : https://prove2.me/theorems/5b95afdf-2181-4666-bc65-a44125c7fc18
-- title:
--   P2 M Global Theory UT Coef Field   inj d46d00fd636b: P2 M Global Theory UT Coef Field   inj d46d00fd636b
-- statement:
--   The P2 M Global Theory UT Coef Field   inj d46d00fd636b construction uses the P2 M Global Theory UT Coef Field   inj d46d00fd636b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAdjoin.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAdjoin.lean#L28-L36

import Mathlib
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_da.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRepresentativesModNsmul
import Definitions.hex_dd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdjoin
import Theorems.hex_40.hex_2a.Thm_P2M_GlobalTheory_UT_CoefVal___inj_83bbc61b7480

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

theorem P2M_GlobalTheory_UT_CoefField___inj_d46d00fd636b : Function.Injective fun ψ : (TF (R := R) E).left ⟶ X => (ιE R E F).left ≫ ψ := by sorry

alias «GlobalTheory».«UT».«CoefField».«ι_inj» := P2M_GlobalTheory_UT_CoefField___inj_d46d00fd636b
