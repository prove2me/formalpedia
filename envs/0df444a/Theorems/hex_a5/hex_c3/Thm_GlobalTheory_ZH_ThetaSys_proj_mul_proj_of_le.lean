-- Prove2me | Theorems.hex_a5.hex_c3.Thm_GlobalTheory_ZH_ThetaSys_proj_mul_proj_of_le
-- name    : GlobalTheory.ZH.ThetaSys.proj_mul_proj_of_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:15:19.771485+00:00
-- url     : https://prove2.me/theorems/a5c3eb3a-0e80-5a4b-a8bb-0d7642bb4568
-- title:
--   Theta Sys: proj mul proj of le
-- statement:
--   The Theta Sys construction uses the proj mul proj of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L224-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L224-L227

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp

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

theorem GlobalTheory.ZH.ThetaSys.proj_mul_proj_of_le [IsDomain o] {T T' : AddSubgroup S.Gam} (h : T' ≤ T) (hT : T ≤ S.perp T)
    (c' : T' →+ ZMod S.N) (c : T →+ ZMod S.N) :
    S.proj T' c' * S.proj T c = if c' = c.comp (AddSubgroup.inclusion h) then S.proj T c else 0 := by sorry
