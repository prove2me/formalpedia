-- Prove2me | Theorems.hex_b0.hex_03.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_pt_eqA
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.pt_eqA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:28:08.408079+00:00
-- url     : https://prove2.me/theorems/b0031c77-7de5-44fe-8327-13d5ee450904
-- title:
--   Simp M: pt eq A
-- statement:
--   The Simp M construction uses the pt eq A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L240-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L240-L242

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
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.pt_eqA {q : ℕ} (A : Fin (q + 1) → V ≃L[ℝ] V) (t : Fin q → ℝ) (y : Fin (q + 1) → V) :
    A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)) = ∑ j, bary t j • A j (y j) := by sorry
