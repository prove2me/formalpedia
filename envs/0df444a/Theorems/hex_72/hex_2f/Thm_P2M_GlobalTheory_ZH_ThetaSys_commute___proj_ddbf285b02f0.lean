-- Prove2me | Theorems.hex_72.hex_2f.Thm_P2M_GlobalTheory_ZH_ThetaSys_commute___proj_ddbf285b02f0
-- name    : P2M_GlobalTheory_ZH_ThetaSys_commute___proj_ddbf285b02f0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:13:07.63726+00:00
-- url     : https://prove2.me/theorems/722f751f-28eb-48a4-94af-6b2cc4e79c9f
-- title:
--   P2 M Global Theory ZH Theta Sys commute   proj ddbf285b02f0: P2 M Global Theory ZH Theta Sys commute   proj ddbf285b02f0
-- statement:
--   The P2 M Global Theory ZH Theta Sys commute   proj ddbf285b02f0 construction uses the P2 M Global Theory ZH Theta Sys commute   proj ddbf285b02f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L190-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L190-L194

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
variable {S}

theorem P2M_GlobalTheory_ZH_ThetaSys_commute___proj_ddbf285b02f0 {T : AddSubgroup S.Gam} (c : T →+ ZMod S.N) {h : S.Gam} (hh : h ∈ S.perp T) :
    Commute (S.ρ h) (S.proj T c) := by sorry

alias «GlobalTheory».«ZH».«ThetaSys».«commute_ρ_proj» := P2M_GlobalTheory_ZH_ThetaSys_commute___proj_ddbf285b02f0
