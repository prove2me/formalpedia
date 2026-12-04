-- Prove2me | Theorems.hex_94.hex_58.Thm_Formalism_MainNotions_Inhab_twoPrimeField_mem_level
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_mem_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:41.774435+00:00
-- url     : https://prove2.me/theorems/9458a150-2915-58e9-8739-141e23ea7eaa
-- title:
--   Inhab: two Prime Field mem level
-- statement:
--   The Inhab construction uses the two Prime Field mem level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L234-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L234-L235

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
variable (u0 u0' : R.A) (ex ex' : Finset ℕ)

theorem Formalism.MainNotions.Inhab.twoPrimeField_mem_level {T : ℕ} (h : T ∈ ex) (hc : Nat.Coprime T B.QS) : T ∈ (host2 B u0 ex).levelPrimes := by sorry
