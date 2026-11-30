-- Prove2me | Theorems.hex_5a.hex_3a.Thm_UpperTheory_nonempty_primitive_root_of_strictly_henselian
-- name    : UpperTheory.nonempty_primitive_root_of_strictly_henselian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:53.192153+00:00
-- url     : https://prove2.me/theorems/5a3aa94a-c003-5097-83e3-45e63bc97fa4
-- title:
--   Upper Theory: nonempty primitive root of strictly henselian
-- statement:
--   The Upper Theory construction uses the nonempty primitive root of strictly henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NonemptyPrimitiveRootOfStrictlyHenselian.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/NonemptyPrimitiveRootOfStrictlyHenselian.lean#L7-L38

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a0.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_NonemptyPrimitiveRootOfStrictlyHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem UpperTheory.nonempty_primitive_root_of_strictly_henselian :
    ∀ (q : ℕ) [NeZero q] (O : Type) [CommRing O], SH O → IsUnit (q : O) → Nonempty (Prim q O) := by sorry
