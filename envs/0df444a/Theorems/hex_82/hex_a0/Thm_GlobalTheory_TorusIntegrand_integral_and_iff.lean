-- Prove2me | Theorems.hex_82.hex_a0.Thm_GlobalTheory_TorusIntegrand_integral_and_iff
-- name    : GlobalTheory.TorusIntegrand.integral_and_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:48:14.254889+00:00
-- url     : https://prove2.me/theorems/82a04529-b3c7-46b0-9439-a26fd6e3d40a
-- title:
--   Torus Integrand: integral and iff
-- statement:
--   The Torus Integrand construction uses the integral and iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricDatumTorusIntegrandEqIndicator.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricDatumTorusIntegrandEqIndicator.lean#L18-L34

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_da.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumTorusIntegrandEqIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.TorusIntegrand
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.TorusIntegrand.integral_and_iff (ϖ : kˣ) (hϖ : (ϖ : k) ∈ 𝒪[k]) (y : k) (n : ℤ) :
    (y ∈ 𝒪[k] ∧ y * (ϖ : k) ^ n ∈ 𝒪[k]) ↔ y * (ϖ : k) ^ (-max 0 (-n)) ∈ 𝒪[k] := by sorry
