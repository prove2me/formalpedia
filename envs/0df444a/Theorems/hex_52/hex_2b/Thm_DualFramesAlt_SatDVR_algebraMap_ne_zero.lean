-- Prove2me | Theorems.hex_52.hex_2b.Thm_DualFramesAlt_SatDVR_algebraMap_ne_zero
-- name    : DualFramesAlt.SatDVR.algebraMap_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:59.470691+00:00
-- url     : https://prove2.me/theorems/522bd8c5-1e4f-4f52-9ab0-85c945cfe714
-- title:
--   Sat DVR: algebra Map ne zero
-- statement:
--   The Sat DVR construction uses the algebra Map ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L21-L22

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

theorem DualFramesAlt.SatDVR.algebraMap_ne_zero {a : O} (ha : a ≠ 0) : algebraMap O K a ≠ 0 := by sorry
