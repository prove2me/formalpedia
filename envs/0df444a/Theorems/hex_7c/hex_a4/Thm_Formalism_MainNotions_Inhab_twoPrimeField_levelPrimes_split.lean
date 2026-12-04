-- Prove2me | Theorems.hex_7c.hex_a4.Thm_Formalism_MainNotions_Inhab_twoPrimeField_levelPrimes_split
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_levelPrimes_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:42.188665+00:00
-- url     : https://prove2.me/theorems/7ca46e46-c14d-5284-83c2-7eda9fe3f428
-- title:
--   Inhab: two Prime Field level Primes split
-- statement:
--   The Inhab construction uses the two Prime Field level Primes split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L208-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L208-L219

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK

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

theorem Formalism.MainNotions.Inhab.twoPrimeField_levelPrimes_split (u0 : R.A) (ex : Finset ℕ) (hex : ∀ p ∈ ex, (host2 B u0 ex).cls p = .splitK) :
    ∀ p ∈ (host2 B u0 ex).levelPrimes, (host2 B u0 ex).cls p = .splitK := by sorry
