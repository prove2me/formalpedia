-- Prove2me | Theorems.hex_ae.hex_ea.Thm_GlobalTheory_PrincipalDatum_trace_act
-- name    : GlobalTheory.PrincipalDatum.trace_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:41.091797+00:00
-- url     : https://prove2.me/theorems/aeeaa55e-0e23-5662-a7bb-c1df8bd8baa5
-- title:
--   Principal Datum: trace act
-- statement:
--   The Principal Datum construction uses the trace act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L81-L94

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
variable {M : Type} [AddCommGroup M] [Module (𝓞 E) M]

theorem GlobalTheory.PrincipalDatum.trace_act (ψ : M →ₗ[𝓞 E] 𝓞 E) (hψ : Function.Injective ψ)
    (hr : Module.finrank ℤ M = Module.finrank ℤ (𝓞 E)) (a : 𝓞 E) :
    LinearMap.trace ℝ _ (act M a) = (Algebra.trace ℤ (𝓞 E) a : ℤ) := by sorry
