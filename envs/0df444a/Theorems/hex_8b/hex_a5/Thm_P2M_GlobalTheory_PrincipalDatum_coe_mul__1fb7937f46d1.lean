-- Prove2me | Theorems.hex_8b.hex_a5.Thm_P2M_GlobalTheory_PrincipalDatum_coe_mul__1fb7937f46d1
-- name    : P2M_GlobalTheory_PrincipalDatum_coe_mul__1fb7937f46d1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:18:40.370791+00:00
-- url     : https://prove2.me/theorems/8ba5ef09-97bf-4299-b5a5-7596d619091f
-- title:
--   P2 M Global Theory Principal Datum coe mul  1fb7937f46d1: P2 M Global Theory Principal Datum coe mul  1fb7937f46d1
-- statement:
--   The P2 M Global Theory Principal Datum coe mul  1fb7937f46d1 construction uses the P2 M Global Theory Principal Datum coe mul  1fb7937f46d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L24-L24

import Mathlib
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ReEqZeroAndImSq
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrincipalDatum
open GlobalTheory.HostModel
variable {E : Type} [Field E] [NumberField E]
omit [NumberField E]

theorem P2M_GlobalTheory_PrincipalDatum_coe_mul__1fb7937f46d1 (a b : 𝓞 E) : ((a * b : 𝓞 E) : E) = a * b := by sorry

alias «GlobalTheory».«PrincipalDatum».«coe_mul'» := P2M_GlobalTheory_PrincipalDatum_coe_mul__1fb7937f46d1
