-- Prove2me | Theorems.hex_72.hex_aa.Thm_P2M_PositivityTheory_KB_StokesSlices_sum_insertNth__846859507bd4
-- name    : P2M_PositivityTheory_KB_StokesSlices_sum_insertNth__846859507bd4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:19.291367+00:00
-- url     : https://prove2.me/theorems/72aac170-c75f-5d31-ab56-32d7d94f2643
-- title:
--   P2 M Positivity Theory KB Stokes Slices sum insert Nth  846859507bd4: P2 M Positivity Theory KB Stokes Slices sum insert Nth  846859507bd4
-- statement:
--   The P2 M Positivity Theory KB Stokes Slices sum insert Nth  846859507bd4 construction uses the P2 M Positivity Theory KB Stokes Slices sum insert Nth  846859507bd4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/SumInsertNth.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/SumInsertNth.lean#L9-L12

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices

theorem P2M_PositivityTheory_KB_StokesSlices_sum_insertNth__846859507bd4 {m : ℕ} (i : Fin (m + 1)) (x : ℝ) (s : Fin m → ℝ) :
    ∑ j, i.insertNth x s j = x + ∑ j, s j := by sorry

alias «PositivityTheory».«KB».«StokesSlices».«sum_insertNth'» := P2M_PositivityTheory_KB_StokesSlices_sum_insertNth__846859507bd4
