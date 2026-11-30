-- Prove2me | Theorems.hex_71.hex_a5.Thm_GlobalTheory_T_eventually_isIntegralInCompletedTensorBasis_mul_explicit
-- name    : GlobalTheory.T.eventually_isIntegralInCompletedTensorBasis_mul_explicit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:13.059161+00:00
-- url     : https://prove2.me/theorems/71a599f0-1b42-554a-8803-b3767a2e1e7f
-- title:
--   T: eventually is Integral In Completed Tensor Basis mul explicit
-- statement:
--   The T construction uses the eventually is Integral In Completed Tensor Basis mul explicit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralInCompletedTensorBasisMulExpStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIsIntegralInCompletedTensorBasisMulExpStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExp
import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExpStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventually_isIntegralInCompletedTensorBasis_mul_explicit : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p), ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ a b : Qv v ⊗[ℚ] G.C, IsIntV G v a → IsIntV G v b → IsIntV G v (a * b) := by sorry
