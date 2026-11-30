-- Prove2me | Theorems.hex_88.hex_15.Thm_Formalism_MainNotions_LemmaBAlt_twisted_action_of_map
-- name    : Formalism.MainNotions.LemmaBAlt.twisted_action_of_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:36.800469+00:00
-- url     : https://prove2.me/theorems/8815ddc9-345f-5fa6-8f6f-58ac578ed0fd
-- title:
--   Lemma BAlt: twisted action of map
-- statement:
--   The Lemma BAlt construction uses the twisted action of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L54-L64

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
variable {R R' B B' : Type*} [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] {ι : Type*} {n : ℕ}
  (LL : Letters ι) (S : Set ι)

theorem Formalism.MainNotions.LemmaBAlt.twisted_action_of_map (φ : R →+* R') (ψ : R' →+* B) (m m' : Matrix (Fin n) (Fin n) B)
    (F : MvPolynomial (ι × Fin n) R) :
    twistedMatrixSubstitution LL S ψ m m' (MvPolynomial.map φ F) = twistedMatrixSubstitution LL S (ψ.comp φ) m m' F := by sorry
