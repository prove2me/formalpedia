-- Prove2me | Theorems.hex_86.hex_ed.Thm_Formalism_MainNotions_Inhab_twoPrimeField_smallModulus
-- name    : Formalism.MainNotions.Inhab.twoPrimeField_smallModulus
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:38.984703+00:00
-- url     : https://prove2.me/theorems/86ed3609-c8ec-5acb-972a-713f71beeb38
-- title:
--   Inhab: two Prime Field small Modulus
-- statement:
--   The Inhab construction uses the two Prime Field small Modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L248-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L248-L248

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

theorem Formalism.MainNotions.Inhab.twoPrimeField_smallModulus : (host2 B u0 ex).QS = B.QS := by sorry
