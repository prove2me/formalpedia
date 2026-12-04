-- Prove2me | Theorems.hex_d3.hex_00.Thm_Formalism_MainNotions_Inhab_Base_mod_eq_one
-- name    : Formalism.MainNotions.Inhab.Base.mod_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:12:46.000257+00:00
-- url     : https://prove2.me/theorems/d300ca29-0040-5007-af32-536f86cb3932
-- title:
--   Base: mod eq one
-- statement:
--   The Base construction uses the mod eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L131-L134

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
open Formalism.MainNotions.Inhab.Base

theorem Formalism.MainNotions.Inhab.Base.mod_eq_one {g : ℕ} (hg : g ≡ 1 [MOD B.condN]) : g % (B.QS * B.q * B.d) = 1 := by sorry
