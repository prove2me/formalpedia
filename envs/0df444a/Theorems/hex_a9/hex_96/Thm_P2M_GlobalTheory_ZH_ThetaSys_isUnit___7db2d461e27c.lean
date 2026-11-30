-- Prove2me | Theorems.hex_a9.hex_96.Thm_P2M_GlobalTheory_ZH_ThetaSys_isUnit___7db2d461e27c
-- name    : P2M_GlobalTheory_ZH_ThetaSys_isUnit___7db2d461e27c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:30.759177+00:00
-- url     : https://prove2.me/theorems/a996b0ab-d052-5cec-b791-f0569ec0c80a
-- title:
--   P2 M Global Theory ZH Theta Sys is Unit   7db2d461e27c: P2 M Global Theory ZH Theta Sys is Unit   7db2d461e27c
-- statement:
--   The P2 M Global Theory ZH Theta Sys is Unit   7db2d461e27c construction uses the P2 M Global Theory ZH Theta Sys is Unit   7db2d461e27c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L161-L162

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
variable {S}
variable (S)

theorem P2M_GlobalTheory_ZH_ThetaSys_isUnit___7db2d461e27c (a : S.Gam) : IsUnit (S.ρ a) := by sorry

alias «GlobalTheory».«ZH».«ThetaSys».«isUnit_ρ» := P2M_GlobalTheory_ZH_ThetaSys_isUnit___7db2d461e27c
