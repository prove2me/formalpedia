-- Prove2me | Theorems.hex_c4.hex_b2.Thm_UpperTheory_isIso_of_bijective_on_simplices
-- name    : UpperTheory.isIso_of_bijective_on_simplices
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:45:56.844783+00:00
-- url     : https://prove2.me/theorems/c4b2ecb2-dc59-5465-bfc3-17921f696e31
-- title:
--   Upper Theory: is Iso of bijective on simplices
-- statement:
--   The Upper Theory construction uses the is Iso of bijective on simplices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsIsoOfBijectiveOnSimplices.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsIsoOfBijectiveOnSimplices.lean#L5-L17

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_9a.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIsoOfBijectiveOnSimplices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow

theorem UpperTheory.isIso_of_bijective_on_simplices :
    ∀ {S S' : Spc} (f : S ⟶ S'), (∀ (k : ℕ) (T : Scheme.{0}), Function.Bijective (fun x : Sx S k T => x.map f)) → IsIso f := by sorry
