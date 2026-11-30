-- Prove2me | Theorems.hex_75.hex_fc.Thm_GlobalTheory_T_exists_int_smul_isAdicIntegralInTensorBasis
-- name    : GlobalTheory.T.exists_int_smul_isAdicIntegralInTensorBasis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:14:54.788367+00:00
-- url     : https://prove2.me/theorems/75fcaba0-5d2d-5d2c-8f07-969883ef2280
-- title:
--   T: exists int smul is Adic Integral In Tensor Basis
-- statement:
--   The T construction uses the exists int smul is Adic Integral In Tensor Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntSmulIsAdicIntegralInTensorBasisStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntSmulIsAdicIntegralInTensorBasisStatement.lean#L9-L11

import Mathlib
import Definitions.hex_a6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasis
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
import Definitions.hex_ee.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntSmulIsAdicIntegralInTensorBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_int_smul_isAdicIntegralInTensorBasis : ∀ (M : Type) [AddCommGroup M] [Module ℚ M] (κ : Type) (b : Module.Basis κ ℚ M)
    (v : HeightOneSpectrum ℤ) (y : v.adicCompletion ℚ ⊗[ℚ] M), ∃ D : ℤ, D ≠ 0 ∧ IsIntB v b (D • y) := by sorry
