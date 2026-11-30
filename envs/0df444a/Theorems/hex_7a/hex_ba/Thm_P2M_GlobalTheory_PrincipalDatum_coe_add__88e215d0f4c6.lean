-- Prove2me | Theorems.hex_7a.hex_ba.Thm_P2M_GlobalTheory_PrincipalDatum_coe_add__88e215d0f4c6
-- name    : P2M_GlobalTheory_PrincipalDatum_coe_add__88e215d0f4c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:51.883443+00:00
-- url     : https://prove2.me/theorems/7abaf36e-6512-5fb8-a542-b55dc26d053e
-- title:
--   P2 M Global Theory Principal Datum coe add  88e215d0f4c6: P2 M Global Theory Principal Datum coe add  88e215d0f4c6
-- statement:
--   The P2 M Global Theory Principal Datum coe add  88e215d0f4c6 construction uses the P2 M Global Theory Principal Datum coe add  88e215d0f4c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L21-L21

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

theorem P2M_GlobalTheory_PrincipalDatum_coe_add__88e215d0f4c6 (a b : 𝓞 E) : ((a + b : 𝓞 E) : E) = a + b := by sorry

alias «GlobalTheory».«PrincipalDatum».«coe_add'» := P2M_GlobalTheory_PrincipalDatum_coe_add__88e215d0f4c6
