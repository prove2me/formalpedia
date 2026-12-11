-- Prove2me | Theorems.hex_8c.hex_6e.Thm_GlobalTheory_InvAlg_galTensor_tmul
-- name    : GlobalTheory.InvAlg.galTensor_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:49:20.620269+00:00
-- url     : https://prove2.me/theorems/8c6e539e-9043-5cfc-b9cd-30e2471161c0
-- title:
--   Inv Alg: gal Tensor tmul
-- statement:
--   The Inv Alg construction uses the gal Tensor tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L69-L71

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvAlg

theorem GlobalTheory.InvAlg.galTensor_tmul {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] (O : Type) [CommRing O]
    [Algebra R O] (σ : GlobalTheory.Mum.Gal (algebraMap R R')) (x : O) (y : R') :
    galTensor O σ (x ⊗ₜ[R] y) = x ⊗ₜ[R] σ.1 y := by sorry

attribute [defeq] GlobalTheory.InvAlg.galTensor_tmul
