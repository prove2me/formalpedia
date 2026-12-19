-- Prove2me | Theorems.hex_50.hex_28.Thm_GlobalTheory_T_mem_inertiaInvariantsCyclotomicAlgebra_iff
-- name    : GlobalTheory.T.mem_inertiaInvariantsCyclotomicAlgebra_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:17:09.759901+00:00
-- url     : https://prove2.me/theorems/5028c298-94de-58a6-874d-2f8651ccdc5e
-- title:
--   T: mem inertia Invariants Cyclotomic Algebra iff
-- statement:
--   The T construction uses the mem inertia Invariants Cyclotomic Algebra iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemInertiaInvariantsCyclotomicAlgebraIffStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemInertiaInvariantsCyclotomicAlgebraIffStatement.lean#L8-L9

import Mathlib
import Definitions.hex_71.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemInertiaInvariantsCyclotomicAlgebraIff
import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemInertiaInvariantsCyclotomicAlgebraIffStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_inertiaInvariantsCyclotomicAlgebra_iff : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ x : A, x ∈ cycAlg l A ↔ ∀ s ∈ ineCyc l A, s (x : Ω) = x := by sorry
