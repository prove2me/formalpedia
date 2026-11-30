-- Prove2me | Theorems.hex_d6.hex_c1.Thm_GlobalTheory_measurePreserving_layer_shear
-- name    : GlobalTheory.measurePreserving_layer_shear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:36:59.889719+00:00
-- url     : https://prove2.me/theorems/d6c16dad-5dd1-5fbf-82ae-e2cd748d3944
-- title:
--   Global Theory: measure Preserving layer shear
-- statement:
--   The Global Theory construction uses the measure Preserving layer shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingTriangularShear.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingTriangularShear.lean#L8-L37

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_5e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingTriangularShear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory

theorem GlobalTheory.measurePreserving_layer_shear (d : ℕ) (p : Fin d → Prop) [DecidablePred p]
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (hf : Measurable f)
    (h : ∀ x y i, ¬ p i → (∀ k, p k → x k = y k) → f x i = f y i) :
    MeasurePreserving (fun (x : Fin d → ℝ) i => if p i then x i else x i + f x i)
      (volume : Measure (Fin d → ℝ)) volume := by sorry
