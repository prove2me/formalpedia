-- Prove2me | Theorems.hex_81.hex_78.Thm_Formalism_MainNotions_Inhab_host2_TNorm_and_cls_splitK_of_prime_eq
-- name    : Formalism.MainNotions.Inhab.host2_TNorm_and_cls_splitK_of_prime_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:50.388647+00:00
-- url     : https://prove2.me/theorems/81780284-5952-5ace-8551-a681b8e7ca39
-- title:
--   Inhab: host2 TNorm and cls split K of prime eq
-- statement:
--   The Inhab construction uses the host2 TNorm and cls split K of prime eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldSatisfiesConditions.lean#L223-L227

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

theorem Formalism.MainNotions.Inhab.host2_TNorm_and_cls_splitK_of_prime_eq (u0 : R.A) (ex : Finset ℕ) {T : ℕ} (hp : T.Prime) {u v : ℤ}
    (hT : (T : ℤ) = (1 + (B.MT : ℕ) * u) ^ 2 + B.d * ((B.MT : ℕ) * v) ^ 2) :
    TNorm (host2 B u0 ex) T ∧ (host2 B u0 ex).cls T = .splitK := by sorry
