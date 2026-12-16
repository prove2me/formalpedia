-- Prove2me | Theorems.hex_d5.hex_01.Thm_GlobalTheory_DefRead_bcLin_sum_smul
-- name    : GlobalTheory.DefRead.bcLin_sum_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:49.423874+00:00
-- url     : https://prove2.me/theorems/d50167e7-0ec0-5a4f-bdef-590fae77aac0
-- title:
--   Def Read: bc Lin sum smul
-- statement:
--   The Def Read construction uses the bc Lin sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCharacterEigenspaceTwistedComplexificatio.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankCharacterEigenspaceTwistedComplexificatio.lean#L21-L32

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_20.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIInfKerEqOfIsBaseChangeFamily
import Definitions.hex_8b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCharacterEigenspaceTwistedComplexificatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BadCount
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefRead

theorem GlobalTheory.DefRead.bcLin_sum_smul {K W G : Type} [Field K] [AddCommGroup W] [Module K W] [Fintype G] (σ : K →+* ℂ)
    (f : G → W →ₗ[K] W) (a : G → K) :
    bcLin σ (∑ g, a g • f g) = ∑ g, σ (a g) • bcLin σ (f g) := by sorry
