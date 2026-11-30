-- Prove2me | Theorems.hex_a3.hex_2b.Thm_DualFramesAlt_SatDVR_exists_isCompl_of_sat
-- name    : DualFramesAlt.SatDVR.exists_isCompl_of_sat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:59.320429+00:00
-- url     : https://prove2.me/theorems/a32bed78-b619-4e71-859e-2a09b8631a94
-- title:
--   Sat DVR: exists is Compl of sat
-- statement:
--   The Sat DVR construction uses the exists is Compl of sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L90-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L90-L119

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

theorem DualFramesAlt.SatDVR.exists_isCompl_of_sat {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M]
    (N : Submodule O M) (hsat : ∀ (a : O) (x : M), a ≠ 0 → a • x ∈ N → x ∈ N) :
    ∃ N₂ : Submodule O M, IsCompl N N₂ := by sorry
