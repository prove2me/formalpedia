-- Prove2me | Theorems.hex_72.hex_25.Thm_GlobalTheory_PDivGroup_convPow_prime_apply_pow_prime
-- name    : GlobalTheory.PDivGroup.convPow_prime_apply_pow_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:45.938152+00:00
-- url     : https://prove2.me/theorems/7225de5c-1f46-5d22-97e3-5880eb917e93
-- title:
--   PDiv Group: conv Pow prime apply pow prime
-- statement:
--   The PDiv Group construction uses the conv Pow prime apply pow prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualConvPowPrimePowApplyPow.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualConvPowPrimePowApplyPow.lean#L12-L20

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.convPow_prime_apply_pow_prime (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0)
    (G : PDivGroup p R) (n : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n) :
    (χ ^ p) (a ^ p) = χ (mulBy R (G.A n) p a) ^ p := by sorry
