-- Prove2me | Theorems.hex_c4.hex_d6.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_isClosed_Sx
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.isClosed_Sx
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:44.834618+00:00
-- url     : https://prove2.me/theorems/c4d62d83-8c97-4748-bcba-2422f8ba0513
-- title:
--   Simp M: is Closed Sx
-- statement:
--   The Simp M construction uses the is Closed Sx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L68-L75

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

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.isClosed_Sx (q : ℕ) : IsClosed (Sx q) := by sorry
