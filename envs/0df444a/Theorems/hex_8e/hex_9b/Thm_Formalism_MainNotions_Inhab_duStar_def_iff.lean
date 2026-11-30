-- Prove2me | Theorems.hex_8e.hex_9b.Thm_Formalism_MainNotions_Inhab_duStar_def_iff
-- name    : Formalism.MainNotions.Inhab.duStar_def_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:05:36.128448+00:00
-- url     : https://prove2.me/theorems/8e9ba559-c7b2-4692-9df4-e84e1bbba5b6
-- title:
--   Inhab: du Star def iff
-- statement:
--   The Inhab construction uses the du Star def iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraNum.lean#L111-L112

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset

theorem Formalism.MainNotions.Inhab.duStar_def_iff (D : D7) (u : D.what₂.Word) :
    (((D.mem u).A.duStar : ℕ) : ℝ) = duStarU D u ↔ (((D.mem u).A.duStar : ℕ) : ℝ) = duStarH D.host (D.hcW u) := by sorry
