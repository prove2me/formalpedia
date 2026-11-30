-- Prove2me | Theorems.hex_87.hex_9c.Thm_P2M_GlobalTheory_ZH_ThetaSys_proj_mul___3d005e07b989
-- name    : P2M_GlobalTheory_ZH_ThetaSys_proj_mul___3d005e07b989
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:33.739827+00:00
-- url     : https://prove2.me/theorems/879c5a36-311b-5f94-80b3-cde036fc99a8
-- title:
--   P2 M Global Theory ZH Theta Sys proj mul   3d005e07b989: P2 M Global Theory ZH Theta Sys proj mul   3d005e07b989
-- statement:
--   The P2 M Global Theory ZH Theta Sys proj mul   3d005e07b989 construction uses the P2 M Global Theory ZH Theta Sys proj mul   3d005e07b989 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L207-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/NormNatCastPadicAlgClOfCoprime.lean#L207-L209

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

theorem P2M_GlobalTheory_ZH_ThetaSys_proj_mul___3d005e07b989 {T : AddSubgroup S.Gam} (hT : T ≤ S.perp T) (c : T →+ ZMod S.N) (t : T) :
    S.proj T c * S.ρ t = S.psi (c t) • S.proj T c := by sorry

alias «GlobalTheory».«ZH».«ThetaSys».«proj_mul_ρ» := P2M_GlobalTheory_ZH_ThetaSys_proj_mul___3d005e07b989
