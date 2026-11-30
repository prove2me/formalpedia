-- Prove2me | Theorems.hex_8b.hex_1c.Thm_PositivityTheory_KB_LocalOverlapAverage_ofReal_norm_sq
-- name    : PositivityTheory.KB.LocalOverlapAverage.ofReal_norm_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:41.939234+00:00
-- url     : https://prove2.me/theorems/8b1cf9aa-b9d6-5603-bfc4-318de886c5dc
-- title:
--   Local Overlap Average: of Real norm sq
-- statement:
--   The Local Overlap Average construction uses the of Real norm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/Assemble.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CompactLocalSets/Assemble.lean#L18-L22

import Definitions.hex_23.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_MeasurableSetSimplex
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM
import Definitions.hex_a4.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage

theorem PositivityTheory.KB.LocalOverlapAverage.ofReal_norm_sq {E : Type} [NormedAddCommGroup E] (v : E) :
    ENNReal.ofReal (‖v‖ ^ 2) = (‖v‖₊ : ℝ≥0∞) ^ 2 := by sorry
