-- Prove2me | Theorems.hex_d2.hex_69.Thm_Formalism_MainNotions_Inhab_norm_mod
-- name    : Formalism.MainNotions.Inhab.norm_mod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:48.246967+00:00
-- url     : https://prove2.me/theorems/d269221c-69e4-5a1c-a43d-38497a757336
-- title:
--   Inhab: norm mod
-- statement:
--   The Inhab construction uses the norm mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L44-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L44-L78

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise

theorem Formalism.MainNotions.Inhab.norm_mod {R : Ranks} (H : Host R) {M T : ℕ} (hM : 0 < M) (π : 𝓞 H.E)
    (h2 : (π : H.E) * H.conj (π : H.E) = (T : H.E)) (h3 : (π - 1) ∈ Ideal.span {((M : ℕ) : 𝓞 H.E)}) :
    T ≡ 1 [MOD M] := by sorry
