-- Prove2me | Theorems.hex_69.hex_40.Thm_P2M_GlobalTheory_InvAlg_eval__eq_mk_of_val_8e5b76bdb29e
-- name    : P2M_GlobalTheory_InvAlg_eval__eq_mk_of_val_8e5b76bdb29e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:18:42.827568+00:00
-- url     : https://prove2.me/theorems/69402644-c1d9-53ae-9b91-40bd0994e295
-- title:
--   P2 M Global Theory Inv Alg eval  eq mk of val 8e5b76bdb29e: P2 M Global Theory Inv Alg eval  eq mk of val 8e5b76bdb29e
-- statement:
--   The P2 M Global Theory Inv Alg eval  eq mk of val 8e5b76bdb29e construction uses the P2 M Global Theory Inv Alg eval  eq mk of val 8e5b76bdb29e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionRingInjectiveInvariantsOfModule.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionRingInjectiveInvariantsOfModule.lean#L67-L72

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionRingInjectiveInvariantsOfModule
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.InvAlg

theorem P2M_GlobalTheory_InvAlg_eval__eq_mk_of_val_8e5b76bdb29e {R : Type} [CommRing R] (I : Ideal R) (y : AdicCompletion I R) (n : ℕ) (b : R)
    (h : y.val n = Submodule.Quotient.mk b) :
    AdicCompletion.evalₐ I n y = Ideal.Quotient.mk _ b := by sorry

alias «GlobalTheory».«InvAlg».«evalₐ_eq_mk_of_val» := P2M_GlobalTheory_InvAlg_eval__eq_mk_of_val_8e5b76bdb29e
