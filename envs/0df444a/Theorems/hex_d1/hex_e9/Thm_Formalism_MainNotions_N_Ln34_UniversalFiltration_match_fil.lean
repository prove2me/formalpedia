-- Prove2me | Theorems.hex_d1.hex_e9.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_match_fil
-- name    : Formalism.MainNotions.N.Ln34.UniversalFiltration.match_fil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:46:51.057704+00:00
-- url     : https://prove2.me/theorems/d1e9c4e0-8817-4e24-a915-b6a8db437522
-- title:
--   Universal Filtration: match fil
-- statement:
--   The Universal Filtration construction uses the match fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FinrankMapMkQ.lean#L26-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FinrankMapMkQ.lean#L26-L101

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

theorem Formalism.MainNotions.N.Ln34.UniversalFiltration.match_fil (I D Oth : Submodule LL X) [FiniteDimensional LL ↥I] [FiniteDimensional LL ↥D]
    (hDO : Disjoint D Oth) (hdim : finrank LL ↥I = finrank LL ↥D) (hDI : D ≤ I ⊔ Oth) :
    Disjoint I Oth ∧ ∀ F : Submodule LL X, F ≤ D → finrank LL ↥(I ⊓ (F ⊔ Oth)) = finrank LL ↥F := by sorry
