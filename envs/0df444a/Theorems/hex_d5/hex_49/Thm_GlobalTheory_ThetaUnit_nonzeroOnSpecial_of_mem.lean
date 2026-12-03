-- Prove2me | Theorems.hex_d5.hex_49.Thm_GlobalTheory_ThetaUnit_nonzeroOnSpecial_of_mem
-- name    : GlobalTheory.ThetaUnit.nonzeroOnSpecial_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:15:30.991148+00:00
-- url     : https://prove2.me/theorems/d54962f5-80b6-5931-a3fd-39ac66e1c952
-- title:
--   Theta Unit: nonzero On Special of mem
-- statement:
--   The Theta Unit construction uses the nonzero On Special of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsExpandsAtOfIntegral.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsExpandsAtOfIntegral.lean#L180-L188

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]

theorem GlobalTheory.ThetaUnit.nonzeroOnSpecial_of_mem (U : Unif I D A G) (s : H0 U.LG.L 1) (g : G.left) (hg : G.hom g = closedPoint R)
    (hs : g ∈ nonzeroLocus s) : NonzeroOnSpecial U s := by sorry
