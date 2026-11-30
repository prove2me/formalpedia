-- Prove2me | Theorems.hex_66.hex_3e.Thm_GlobalTheory_CosetIntegralZero_continuous_cosetAvg
-- name    : GlobalTheory.CosetIntegralZero.continuous_cosetAvg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:25:13.889266+00:00
-- url     : https://prove2.me/theorems/663ec5fb-3d19-5d66-80c8-0adda992b55c
-- title:
--   Coset Integral Zero: continuous coset Avg
-- statement:
--   The Coset Integral Zero construction uses the continuous coset Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralMulEqZeroOfCosetIntegralEqZero.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralMulEqZeroOfCosetIntegralEqZero.lean#L23-L37

import Mathlib
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Definitions.hex_da.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulEqZeroOfCosetIntegralEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology Set Filter
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CosetIntegralZero
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

theorem GlobalTheory.CosetIntegralZero.continuous_cosetAvg [LocallyCompactSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    (ν : Measure H) [IsFiniteMeasureOnCompacts ν] {ψ : G → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Continuous (cosetAvg H ν ψ) := by sorry
