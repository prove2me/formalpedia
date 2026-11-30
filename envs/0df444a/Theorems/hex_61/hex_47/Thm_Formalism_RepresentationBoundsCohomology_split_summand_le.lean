-- Prove2me | Theorems.hex_61.hex_47.Thm_Formalism_RepresentationBoundsCohomology_split_summand_le
-- name    : Formalism.RepresentationBoundsCohomology.split_summand_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:51:46.119353+00:00
-- url     : https://prove2.me/theorems/6147d5ab-f218-5fd6-b037-21353d157a73
-- title:
--   Representation Bounds Cohomology: split summand le
-- statement:
--   The Representation Bounds Cohomology construction uses the split summand le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionLengthCounts/TheoremFiveSplitOfBounds.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/TorsionLengthCounts/TheoremFiveSplitOfBounds.lean#L26-L30

import Definitions.hex_4a.hex_bd.Def_Formalism_WachLatticeTwists_StatementSplit
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_04.hex_1a.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_TheoremFiveSplitOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology

theorem Formalism.RepresentationBoundsCohomology.split_summand_le (a x c h y1 y2 L : ℕ∞) (j n : ℕ) (hj : j ≤ n) (hL : L ≤ y1 + y2) :
    a + (j : ℕ∞) * x + c + h + L ≤ a + (n : ℕ∞) * x + c + h + y1 + y2 := by sorry
