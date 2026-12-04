-- Prove2me | Theorems.hex_8e.hex_f3.Thm_GlobalTheory_HCChar_Model_ds_case
-- name    : GlobalTheory.HCChar.Model.ds_case
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:04.800217+00:00
-- url     : https://prove2.me/theorems/8ef3a2cd-31e8-5309-8a03-324dba1b9a2b
-- title:
--   Model: ds case
-- statement:
--   The Model construction uses the ds case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsGlobalCharDetPow.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsGlobalCharDetPow.lean#L69-L75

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

theorem GlobalTheory.HCChar.Model.ds_case (n : ℕ) (s : Bool) (m : ℤ) (μ : Measure (UJ fun _ : Fin n => s)) [μ.IsHaarMeasure] :
    IsHCParam (lamDet n m) ∧ IsDS (fun _ : Fin n => s) (lamDet n m) (detPow n m) ∧
      ∀ h : IsURepOn (UJset fun _ : Fin n => s) (detPow n m), ∃ Θ, IsGlobalChar μ (ujRep h) Θ ∧
        ∀ θ : Fin n → ℝ, IsRegSS (ujMat (fun _ : Fin n => s) (torusPt _ θ)) →
          Θ (torusPt _ θ) = dsChar (fun _ : Fin n => s) (lamDet n m) θ := by sorry
