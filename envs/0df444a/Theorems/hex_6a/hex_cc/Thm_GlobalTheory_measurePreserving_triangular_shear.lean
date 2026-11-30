-- Prove2me | Theorems.hex_6a.hex_cc.Thm_GlobalTheory_measurePreserving_triangular_shear
-- name    : GlobalTheory.measurePreserving_triangular_shear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:37:00.604291+00:00
-- url     : https://prove2.me/theorems/6accf7f2-c95e-55b0-94bc-a2e6e13d0476
-- title:
--   Global Theory: measure Preserving triangular shear
-- statement:
--   The Global Theory construction uses the measure Preserving triangular shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingTriangularShear.lean#L39-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingTriangularShear.lean#L39-L85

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

theorem GlobalTheory.measurePreserving_triangular_shear (d : ℕ) (deg : Fin d → ℕ)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) (hf : Measurable f)
    (h : ∀ x y i, (∀ k, deg k < deg i → x k = y k) → f x i = f y i) :
    MeasurePreserving (fun x => x + f x) (volume : Measure (Fin d → ℝ)) volume := by sorry
