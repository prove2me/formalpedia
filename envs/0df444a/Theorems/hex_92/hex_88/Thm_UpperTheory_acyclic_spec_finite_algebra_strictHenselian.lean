-- Prove2me | Theorems.hex_92.hex_88.Thm_UpperTheory_acyclic_spec_finite_algebra_strictHenselian
-- name    : UpperTheory.acyclic_spec_finite_algebra_strictHenselian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:45:42.40134+00:00
-- url     : https://prove2.me/theorems/928840b8-6293-5631-8a89-82c0710fa1df
-- title:
--   Upper Theory: acyclic spec finite algebra strict Henselian
-- statement:
--   The Upper Theory construction uses the acyclic spec finite algebra strict Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyclicSpecFiniteAlgebraStrictHenselian.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyclicSpecFiniteAlgebraStrictHenselian.lean#L79-L89

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_53.hex_e3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomologyFunctorialityAxiomsHold
import Definitions.hex_b2.hex_cd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistedCohomologySpecProdBijectiveProd
import Definitions.hex_65.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecFiniteAlgebraStrictHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory.Cb.AcycFin

theorem UpperTheory.acyclic_spec_finite_algebra_strictHenselian :
    ∀ (q : ℕ) (O A : Type) [CommRing O] [CommRing A] [Algebra O A] [Module.Finite O A], SH O → IsUnit (q : O) → Acyc q (sp A) := by sorry
