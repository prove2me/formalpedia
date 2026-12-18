-- Prove2me | Theorems.hex_6b.hex_7a.Thm_GlobalTheory_T_eq_counit_of_heightOne_cotangentPullback_zero
-- name    : GlobalTheory.T.eq_counit_of_heightOne_cotangentPullback_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:28:28.48962+00:00
-- url     : https://prove2.me/theorems/6b7a0d78-6ea3-5e12-a8a7-9b4773956287
-- title:
--   T: eq counit of height One cotangent Pullback zero
-- statement:
--   The T construction uses the eq counit of height One cotangent Pullback zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqCounitOfHeightOneCotangentPullbackZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqCounitOfHeightOneCotangentPullbackZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqCounitOfHeightOneCotangentPullbackZero
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_e0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqCounitOfHeightOneCotangentPullbackZeroStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_counit_of_heightOne_cotangentPullback_zero : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (C : Type) [CommRing C] [HopfAlgebra k C] [IsCocomm k C] [Module.Finite k C] (D : Type) [CommRing D] [HopfAlgebra k D] [IsCocomm k D] [Module.Finite k D] (f : D →ₐc[k] C), (∀ a ∈ augIdeal k C, a ^ p = 0) → cotMap f = 0 → ∀ d, f d = algebraMap k C (counit (R := k) d) := by sorry
