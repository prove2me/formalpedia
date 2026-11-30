-- Prove2me | Theorems.hex_70.hex_ca.Thm_DualFramesAlt_SatDVR_saturated_comap_coordinateMap_of_isPrincipalIdealRing
-- name    : DualFramesAlt.SatDVR.saturated_comap_coordinateMap_of_isPrincipalIdealRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:14.045049+00:00
-- url     : https://prove2.me/theorems/70caea6b-78e0-5e08-802f-3cecd45ed1fd
-- title:
--   Sat DVR: saturated comap coordinate Map of is Principal Ideal Ring
-- statement:
--   The Sat DVR construction uses the saturated comap coordinate Map of is Principal Ideal Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L133-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L133-L147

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

theorem DualFramesAlt.SatDVR.saturated_comap_coordinateMap_of_isPrincipalIdealRing {O K : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ} (W : Submodule K (Fin r → K)) :
    (∀ (a : O) (x : Fin r → O), a ≠ 0 → a • x ∈ (W.restrictScalars O).comap (toK O K r) →
        x ∈ (W.restrictScalars O).comap (toK O K r)) ∧
      Module.finrank O ((W.restrictScalars O).comap (toK O K r)) ≤ Module.finrank K W := by sorry
