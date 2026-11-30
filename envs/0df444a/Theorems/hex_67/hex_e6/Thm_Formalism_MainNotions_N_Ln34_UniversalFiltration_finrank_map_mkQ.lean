-- Prove2me | Theorems.hex_67.hex_e6.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_finrank_map_mkQ
-- name    : Formalism.MainNotions.N.Ln34.UniversalFiltration.finrank_map_mkQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:52.163452+00:00
-- url     : https://prove2.me/theorems/67e65ccf-6347-4ff9-a49b-2eaa82b71fa5
-- title:
--   Universal Filtration: finrank map mk Q
-- statement:
--   The Universal Filtration construction uses the finrank map mk Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FinrankMapMkQ.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FinrankMapMkQ.lean#L11-L24

import Mathlib
import Definitions.hex_45.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FinrankMapMkQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Module
variable {LL X : Type*} [Field LL] [AddCommGroup X] [Module LL X]

theorem Formalism.MainNotions.N.Ln34.UniversalFiltration.finrank_map_mkQ (Oth S : Submodule LL X) (h : Disjoint S Oth) :
    finrank LL ↥(S.map Oth.mkQ) = finrank LL ↥S := by sorry
