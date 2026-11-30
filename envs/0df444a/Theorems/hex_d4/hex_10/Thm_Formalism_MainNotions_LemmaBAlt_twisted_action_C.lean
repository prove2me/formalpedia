-- Prove2me | Theorems.hex_d4.hex_10.Thm_Formalism_MainNotions_LemmaBAlt_twisted_action_C
-- name    : Formalism.MainNotions.LemmaBAlt.twisted_action_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:01:22.548856+00:00
-- url     : https://prove2.me/theorems/d410c479-ae34-4085-987a-1335f4a4332c
-- title:
--   Lemma BAlt: twisted action C
-- statement:
--   The Lemma BAlt construction uses the twisted action C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L29-L31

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

theorem Formalism.MainNotions.LemmaBAlt.twisted_action_C (φ : R →+* B) (m m' : Matrix (Fin n) (Fin n) B) (c : R) :
    twistedMatrixSubstitution LL S φ m m' (C c) = C (φ c) := by sorry
