-- Prove2me | Theorems.hex_b3.hex_18.Thm_PositivityTheory_KB_discrete_specialLinearGroup_ringOfIntegers
-- name    : PositivityTheory.KB.discrete_specialLinearGroup_ringOfIntegers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:20:26.941651+00:00
-- url     : https://prove2.me/theorems/b318b234-ad42-53aa-a22b-e215347d4ad3
-- title:
--   KB: discrete special Linear Group ring Of Integers
-- statement:
--   The KB construction uses the discrete special Linear Group ring Of Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/DiscreteSpecialLinearGroupRingOfIntegers.lean#L52-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/DiscreteSpecialLinearGroupRingOfIntegers.lean#L52-L98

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
open PositivityTheory PositivityTheory.KB
open MomentRationality MomentRationality.Disc

theorem PositivityTheory.KB.discrete_specialLinearGroup_ringOfIntegers : SDisc := by sorry
