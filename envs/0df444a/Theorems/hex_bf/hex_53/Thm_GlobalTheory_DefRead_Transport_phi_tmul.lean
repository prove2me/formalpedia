-- Prove2me | Theorems.hex_bf.hex_53.Thm_GlobalTheory_DefRead_Transport_phi_tmul
-- name    : GlobalTheory.DefRead.Transport.phi_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:14:46.778618+00:00
-- url     : https://prove2.me/theorems/bf530326-e49b-5770-9acd-75477268308f
-- title:
--   Transport: phi tmul
-- statement:
--   The Transport construction uses the phi tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPermutedDirectSumComplexification.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPermutedDirectSumComplexification.lean#L36-L37

import Mathlib
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPermutedDirectSumComplexification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DefRead GlobalTheory.DefRead.Transport
variable {Ks LL WL C : Type} [Field Ks] [Field LL] [Algebra Ks LL] [AddCommGroup WL] [Module LL WL] [Module Ks WL]
    [IsScalarTower Ks LL WL] [AddCommGroup C] [Module Ks C] [Algebra Ks ℂ] [Algebra LL ℂ] [IsScalarTower Ks LL ℂ]

theorem GlobalTheory.DefRead.Transport.phi_tmul (e : C →ₗ[Ks] WL) (z : ℂ) (f : C) : phi e (z ⊗ₜ[Ks] f) = z ⊗ₜ[LL] e f := by sorry
