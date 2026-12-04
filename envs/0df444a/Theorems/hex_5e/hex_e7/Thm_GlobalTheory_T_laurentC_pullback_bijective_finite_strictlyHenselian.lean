-- Prove2me | Theorems.hex_5e.hex_e7.Thm_GlobalTheory_T_laurentC_pullback_bijective_finite_strictlyHenselian
-- name    : GlobalTheory.T.laurentC_pullback_bijective_finite_strictlyHenselian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:25:55.804204+00:00
-- url     : https://prove2.me/theorems/5ee7c74c-43cf-5cc3-85db-29bb655247c8
-- title:
--   T: laurent C pullback bijective finite strictly Henselian
-- statement:
--   The T construction uses the laurent C pullback bijective finite strictly Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCPullbackBijectiveFiniteStrictlyHenselianStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCPullbackBijectiveFiniteStrictlyHenselianStatement.lean#L8-L10

import Mathlib
import Definitions.hex_1d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCPullbackBijectiveFiniteStrictlyHenselian
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_30.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCPullbackBijectiveFiniteStrictlyHenselianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.laurentC_pullback_bijective_finite_strictlyHenselian : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ (T : Type) [CommRing T] [Algebra A T],
  Module.Finite A T → ∀ i : ℤ, Function.Bijective (pull _ (spMap (LaurentPolynomial.C : T →+* LaurentPolynomial T)) (tw q i) 0) := by sorry
