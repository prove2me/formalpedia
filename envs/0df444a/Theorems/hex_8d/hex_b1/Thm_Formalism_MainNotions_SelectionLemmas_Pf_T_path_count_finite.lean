-- Prove2me | Theorems.hex_8d.hex_b1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_path_count_finite
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.T.path_count_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:45:14.817555+00:00
-- url     : https://prove2.me/theorems/8db10476-4061-4030-8893-ec0650d25d51
-- title:
--   T: path count finite
-- statement:
--   The T construction uses the path count finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/WindowSmall.lean#L87-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/WindowSmall.lean#L87-L178

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_f3.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WindowSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.T.path_count_finite : PathCountFinite := by sorry
