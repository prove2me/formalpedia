-- Prove2me | Theorems.hex_a1.hex_ad.Thm_Formalism_MainNotions_Inhab_twoPrimeField_satisfies_conditions
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_satisfies_conditions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:48.661146+00:00
-- url     : https://prove2.me/theorems/a1ad39f1-4026-57e4-884e-083268ce427a
-- title:
--   Inhab: two Prime Field satisfies conditions
-- statement:
--   The Inhab construction uses the two Prime Field satisfies conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L149-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L149-L206

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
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
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)

theorem Formalism.MainNotions.Inhab.twoPrimeField_satisfies_conditions (u0 : R.A) (ex : Finset ℕ) : HostOk x eps Cp (host2 B u0 ex) := by sorry
