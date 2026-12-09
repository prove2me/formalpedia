-- Prove2me | Theorems.hex_74.hex_a3.Thm_GlobalTheory_MBLow_EpsVal_sec_snd
-- name    : GlobalTheory.MBLow.EpsVal.sec_snd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T19:10:26.100893+00:00
-- url     : https://prove2.me/theorems/74a35733-842b-50ac-923c-5d13ea7e4a38
-- title:
--   Eps Val: sec snd
-- statement:
--   The Eps Val construction uses the sec snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValueTangentLiftEqFirstJet.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValueTangentLiftEqFirstJet.lean#L31-L32

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_49.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueTangentLiftEqFirstJet
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_84.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_sec_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.EpsVal
open GlobalTheory.TangentOrigin

theorem GlobalTheory.MBLow.EpsVal.sec_snd (A : Over (Sp ℂ)) : (sec A).left ≫ (snd (baseOver (Sp ℂ)) A).left = 𝟙 A.left := by sorry
