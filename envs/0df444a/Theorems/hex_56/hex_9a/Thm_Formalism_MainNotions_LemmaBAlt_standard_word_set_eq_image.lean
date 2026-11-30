-- Prove2me | Theorems.hex_56.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_standard_word_set_eq_image
-- name    : Formalism.MainNotions.LemmaBAlt.standard_word_set_eq_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:54:43.486651+00:00
-- url     : https://prove2.me/theorems/569aedc3-3fab-507b-aabc-15bc22f120f3
-- title:
--   Lemma BAlt: standard word set eq image
-- statement:
--   The Lemma BAlt construction uses the standard word set eq image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L250-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L250-L256

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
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
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.LemmaBAlt.standard_word_set_eq_image (R : Type*) [CommRing R] (cond : PPath n N LL B → Prop) :
    {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ cond P ∧ G = Psi R P.mu I} =
      columnWord LL B R '' {x | cond x.1.1} := by sorry
