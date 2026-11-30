-- Prove2me | Theorems.hex_bb.hex_79.Thm_GlobalTheory_T_norm_section_sq_smooth
-- name    : GlobalTheory.T.norm_section_sq_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:19.245252+00:00
-- url     : https://prove2.me/theorems/bb79d275-7427-4e35-84b4-743c5d16ab23
-- title:
--   T: norm section sq smooth
-- statement:
--   The T construction uses the norm section sq smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSectionSqSmoothStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSectionSqSmoothStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSectionSqSmooth
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSectionSqSmoothStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_section_sq_smooth : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → A.Smooth (fun y => normSec L s y ^ 2) := by sorry
