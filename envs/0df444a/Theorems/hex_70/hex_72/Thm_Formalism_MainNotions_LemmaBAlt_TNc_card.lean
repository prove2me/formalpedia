-- Prove2me | Theorems.hex_70.hex_72.Thm_Formalism_MainNotions_LemmaBAlt_TNc_card
-- name    : Formalism.MainNotions.LemmaBAlt.TNc_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:17:33.527837+00:00
-- url     : https://prove2.me/theorems/70720b7b-4a77-5741-95e7-91398dc78a68
-- title:
--   Lemma BAlt: TNc card
-- statement:
--   The Lemma BAlt construction uses the TNc card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L117-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L117-L145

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

theorem Formalism.MainNotions.LemmaBAlt.TNc_card (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c)
    (hdom : ∀ i, Dominant (mu i)) (hc : 1 ≤ c) (j : ℕ) (hj : j ≤ N) :
    ∀ J'', TNc R mu c j J'' ≠ 0 → J''.card = colH (mu ⟨j, by omega⟩) c - r := by sorry
