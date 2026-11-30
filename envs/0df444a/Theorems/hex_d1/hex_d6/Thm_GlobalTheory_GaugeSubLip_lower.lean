-- Prove2me | Theorems.hex_d1.hex_d6.Thm_GlobalTheory_GaugeSubLip_lower
-- name    : GlobalTheory.GaugeSubLip.lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:29.10185+00:00
-- url     : https://prove2.me/theorems/d1d65401-e88e-5997-85a1-39ae4d1dbc97
-- title:
--   Gauge Sub Lip: lower
-- statement:
--   The Gauge Sub Lip construction uses the lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitarySubgroupChartAlmostIsometricNearOne.lean#L117-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitarySubgroupChartAlmostIsometricNearOne.lean#L117-L168

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_00.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitarySubgroupChartAlmostIsometricNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubLip
open Formalism.REAL GlobalTheory.GaugeSubLoc
variable {n d : ℕ}
variable {ε : Fin n → Bool}
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.GaugeSubLip.lower (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (E : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A)
    (hE : ∀ i k, trForm n (E i) (E k) = if i = k then 1 else 0)
    (hsp : ∀ X, (X ∈ A ∧ inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) (δ : ℝ) (hδ : δ ≤ 1)
    (g h : UJ ε) (hg : uMat g - 1 ∈ A) (hh : uMat h - 1 ∈ A)
    (hg' : Real.sqrt (hs (uMat g - 1)) < δ) (hh' : Real.sqrt (hs (uMat h - 1)) < δ) :
    (1 - 3 * δ) * Real.sqrt (hs (uMat g - uMat h)) ≤ ‖coord E (uMat g - uMat h)‖ := by sorry
