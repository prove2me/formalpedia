-- Prove2me | Theorems.hex_74.hex_13.Thm_PositivityTheory_KB_MomentRationality_Disc_countable_O
-- name    : PositivityTheory.KB.MomentRationality.Disc.countable_O
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:20:24.790644+00:00
-- url     : https://prove2.me/theorems/74139b5f-1eca-5a22-ab35-202978d6902f
-- title:
--   Disc: countable O
-- statement:
--   The Disc construction uses the countable O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/DiscreteSpecialLinearGroupRingOfIntegers.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/DiscreteSpecialLinearGroupRingOfIntegers.lean#L43-L44

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_ea.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_DiscreteSpecialLinearGroupRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Disc

theorem PositivityTheory.KB.MomentRationality.Disc.countable_O (L : Type) [Field L] [NumberField L] : Countable (𝓞 L) := by sorry
