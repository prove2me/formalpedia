-- Prove2me | Theorems.hex_ca.hex_77.Thm_Formalism_MainNotions_N_Ln17_isAdicComplete_integers_local
-- name    : Formalism.MainNotions.N.Ln17.isAdicComplete_integers_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:30.157147+00:00
-- url     : https://prove2.me/theorems/ca77004f-dbbf-5266-866e-454c2375db7f
-- title:
--   Ln17: is Adic Complete integers local
-- statement:
--   The Ln17 construction uses the is Adic Complete integers local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsAdicCompleteOfIdealPowLe.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsAdicCompleteOfIdealPowLe.lean#L37-L73

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_33.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsAdicCompleteOfIdealPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17

theorem Formalism.MainNotions.N.Ln17.isAdicComplete_integers_local : ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l),
    IsAdicComplete (IsLocalRing.maximalIdeal ↥(OL LL)) ↥(OL LL) := by sorry
