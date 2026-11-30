-- Prove2me | Theorems.hex_95.hex_ad.Thm_Formalism_MainNotions_LemmaBAlt_condUS_vec
-- name    : Formalism.MainNotions.LemmaBAlt.condUS_vec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:19.916325+00:00
-- url     : https://prove2.me/theorems/95ad7488-9019-5975-b9d3-1348b5ed543a
-- title:
--   Lemma BAlt: cond US vec
-- statement:
--   The Lemma BAlt construction uses the cond US vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L147-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L147-L148

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open B2
variable {N r K : ℕ} (R : Type) [CommRing R]

theorem Formalism.MainNotions.LemmaBAlt.condUS_vec (LL : LiftLetters (Fin N)) (i : Fin N) (m : Fin (r + K)) (hv : LL.vec i = true) :
    condUS LL i m ↔ r ≤ m.val := by sorry
