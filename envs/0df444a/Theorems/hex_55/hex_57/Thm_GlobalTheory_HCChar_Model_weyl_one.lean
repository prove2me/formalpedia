-- Prove2me | Theorems.hex_55.hex_57.Thm_GlobalTheory_HCChar_Model_weyl_one
-- name    : GlobalTheory.HCChar.Model.weyl_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:49.106203+00:00
-- url     : https://prove2.me/theorems/55573781-afab-5953-bb86-6f73461eb587
-- title:
--   Model: weyl one
-- statement:
--   The Model construction uses the weyl one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsGlobalCharDetPow.lean#L77-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsGlobalCharDetPow.lean#L77-L108

import Mathlib
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsGlobalCharDetPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.FormalDegree.Model
open Formalism.REAL (UJ KG muK Jm)
open Formalism.QuantumDeterminants (IsHCParam IsCRepOn)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsDS UJset)
open GlobalTheory.FlagMeas (IsIsoFlag flagM)
open GlobalTheory.FlagMeas.Model (e2 W2)
open scoped ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.HCChar GlobalTheory.HCChar.Model

theorem GlobalTheory.HCChar.Model.weyl_one (e : Bool) (μ : Measure (UJ ![e])) [μ.IsHaarMeasure] (𝒯 : Finset (Subgroup (UJ ![e])))
    (h𝒯 : IsCartanSystem 𝒯) (dt : ∀ T : Subgroup (UJ ![e]), Measure T) (hdt : ∀ T ∈ 𝒯, (dt T).IsHaarMeasure)
    (F : UJ ![e] → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F g ∂μ = ∑ T ∈ 𝒯, (weylOrder T : ℝ≥0∞)⁻¹ *
      ∫⁻ t : T, ‖weylDisc (ujMat ![e] t)‖ₑ * ∫⁻ q, F (q.out⁻¹ * t * q.out) ∂quotMeas T (dt T) μ ∂dt T := by sorry
