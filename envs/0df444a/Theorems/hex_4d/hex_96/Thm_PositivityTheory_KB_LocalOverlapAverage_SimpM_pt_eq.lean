-- Prove2me | Theorems.hex_4d.hex_96.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_pt_eq
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.pt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:53.799078+00:00
-- url     : https://prove2.me/theorems/4d96c6d1-a3ce-4141-b99c-6f83b33a15b5
-- title:
--   Simp M: pt eq
-- statement:
--   The Simp M construction uses the pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L27-L31

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.pt_eq {q : ℕ} (t : Fin q → ℝ) (y : Fin (q + 1) → V) :
    y 0 + ∑ j, t j • (y j.succ - y 0) = ∑ j, bary t j • y j := by sorry
