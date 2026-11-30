-- Prove2me | Theorems.hex_c6.hex_37.Thm_PositivityTheory_KB_StokesSlices_Hyp_hyp_step
-- name    : PositivityTheory.KB.StokesSlices.Hyp.hyp_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:00:00.616242+00:00
-- url     : https://prove2.me/theorems/c637cfcc-d33b-5456-b633-90f87320fdba
-- title:
--   Hyp: hyp step
-- statement:
--   The Hyp construction uses the hyp step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/InsertNthSuccEq.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/InsertNthSuccEq.lean#L124-L133

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_7a.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_InsertNthSuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
open PositivityTheory.KB.StokesSlices.Hyp
variable {n : ℕ}

theorem PositivityTheory.KB.StokesSlices.Hyp.hyp_step (m : ℕ) (G : (Fin (m + 1) → ℝ) → ℝ) (i : Fin m) :
    ∫ s in Δ m, G (i.succ.insertNth (1 - ∑ j, s j) s) =
      ∫ s in Δ m, G (i.castSucc.insertNth (1 - ∑ j, s j) s) := by sorry
