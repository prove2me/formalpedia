-- Prove2me | Theorems.hex_a0.hex_71.Thm_GlobalTheory_SmoothNormSq_normSec_sq_smooth
-- name    : GlobalTheory.SmoothNormSq.normSec_sq_smooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:17.45655+00:00
-- url     : https://prove2.me/theorems/a071b864-850f-4a9d-9be5-9cab52779fe9
-- title:
--   Smooth Norm Sq: norm Sec sq smooth
-- statement:
--   The Smooth Norm Sq construction uses the norm Sec sq smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSectionSqSmooth.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSectionSqSmooth.lean#L8-L36

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_a3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSectionSqSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.SmoothNormSq

theorem GlobalTheory.SmoothNormSq.normSec_sq_smooth : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → A.Smooth (fun y => normSec L s y ^ 2) := by sorry
