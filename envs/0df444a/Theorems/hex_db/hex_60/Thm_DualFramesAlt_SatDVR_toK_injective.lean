-- Prove2me | Theorems.hex_db.hex_60.Thm_DualFramesAlt_SatDVR_toK_injective
-- name    : DualFramesAlt.SatDVR.toK_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:24.935509+00:00
-- url     : https://prove2.me/theorems/db604f49-1e57-479b-a011-75b2d8fa4998
-- title:
--   Sat DVR: to K injective
-- statement:
--   The Sat DVR construction uses the to K injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L16-L19

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}

theorem DualFramesAlt.SatDVR.toK_injective : Function.Injective (toK O K r) := by sorry
