-- Prove2me | Theorems.hex_be.hex_33.Thm_PositivityTheory_KB_StokesSlices_P_insertNth
-- name    : PositivityTheory.KB.StokesSlices.P_insertNth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:12:30.978361+00:00
-- url     : https://prove2.me/theorems/be332b81-3d86-45a0-9509-3a89912a23f7
-- title:
--   Stokes Slices: P insert Nth
-- statement:
--   The Stokes Slices construction uses the P insert Nth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/PInsertNth.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/PInsertNth.lean#L42-L47

import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.KB.StokesSlices.P_insertNth {q : ℕ} (y : Fin (q + 2) → V) (i : Fin (q + 1)) (x : ℝ) (s : Fin q → ℝ) :
    y 0 + ∑ j, (i.insertNth x s : Fin (q + 1) → ℝ) j • (y j.succ - y 0) =
      y 0 + x • (y i.succ - y 0) + ∑ j, s j • (y (i.succAbove j).succ - y 0) := by sorry
