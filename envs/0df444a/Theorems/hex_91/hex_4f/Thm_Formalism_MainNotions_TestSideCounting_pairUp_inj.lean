-- Prove2me | Theorems.hex_91.hex_4f.Thm_Formalism_MainNotions_TestSideCounting_pairUp_inj
-- name    : Formalism.MainNotions.TestSideCounting.pairUp_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:50:07.180557+00:00
-- url     : https://prove2.me/theorems/914f78d7-f4c7-5c8f-8045-95ca6e2b7048
-- title:
--   Test Side Counting: pair Up inj
-- statement:
--   The Test Side Counting construction uses the pair Up inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ThAllMonomial.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ThAllMonomial.lean#L91-L97

import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Definitions.hex_56.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThAllMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv)
variable (F : Type) [Field F] (n' m : ℕ) (vec : Fin n' → Bool) (d : Fin n' → ℕ) {X : Fin n' → Type}
  (b : ∀ s, X s → MvPolynomial (Fin (m + 1) × Fin (m + 1)) F)

theorem Formalism.MainNotions.TestSideCounting.pairUp_inj {n' : ℕ} {A X : Fin n' → Type} : Function.Injective (pairUp (A := A) (X := X)) := by sorry
