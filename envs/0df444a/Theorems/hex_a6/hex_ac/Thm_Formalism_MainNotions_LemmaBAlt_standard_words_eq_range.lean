-- Prove2me | Theorems.hex_a6.hex_ac.Thm_Formalism_MainNotions_LemmaBAlt_standard_words_eq_range
-- name    : Formalism.MainNotions.LemmaBAlt.standard_words_eq_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:54:54.563729+00:00
-- url     : https://prove2.me/theorems/a6ace9ca-3633-594e-be34-a1255b06fff5
-- title:
--   Lemma BAlt: standard words eq range
-- statement:
--   The Lemma BAlt construction uses the standard words eq range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L258-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L258-L264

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

theorem Formalism.MainNotions.LemmaBAlt.standard_words_eq_range (R : Type*) [CommRing R] :
    {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi R P.mu I} =
      Set.range (columnWord LL B R) := by sorry
