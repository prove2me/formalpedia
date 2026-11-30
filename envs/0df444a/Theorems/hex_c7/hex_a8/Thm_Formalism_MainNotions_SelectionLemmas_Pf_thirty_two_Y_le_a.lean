-- Prove2me | Theorems.hex_c7.hex_a8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_thirty_two_Y_le_a
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.thirty_two_Y_le_a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:27.920213+00:00
-- url     : https://prove2.me/theorems/c7a864e0-1cd9-5b77-9779-4e0038b8e3fb
-- title:
--   Pf: thirty two Y le a
-- statement:
--   The Pf construction uses the thirty two Y le a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L92-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/FrameZeroStrictMono.lean#L92-L104

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}

theorem Formalism.MainNotions.SelectionLemmas.Pf.thirty_two_Y_le_a (hX : X.Hyp p K) : 32 * X.Y ≤ X.a := by sorry
