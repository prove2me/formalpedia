-- Prove2me | Theorems.hex_d9.hex_cb.Thm_PositivityTheory_KB_LocalOverlapAverage_SimpM_mem_KS
-- name    : PositivityTheory.KB.LocalOverlapAverage.SimpM.mem_KS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:19:53.319141+00:00
-- url     : https://prove2.me/theorems/d9cb2e8d-514d-430a-94a1-5b3bb19d24ea
-- title:
--   Simp M: mem KS
-- statement:
--   The Simp M construction uses the mem KS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/SimpBdM.lean#L37-L40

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

theorem PositivityTheory.KB.LocalOverlapAverage.SimpM.mem_KS {q : ℕ} (A : Fin (q + 1) → V →L[ℝ] V) (B : Set V) {t : Fin q → ℝ} (ht : t ∈ Sx q)
    {y : Fin (q + 1) → V} (hy : ∀ j, y j ∈ B) :
    A 0 (y 0) + ∑ j, t j • (A j.succ (y j.succ) - A 0 (y 0)) ∈ KS A B := by sorry
