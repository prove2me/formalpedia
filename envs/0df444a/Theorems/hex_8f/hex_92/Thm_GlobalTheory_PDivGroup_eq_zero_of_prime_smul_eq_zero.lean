-- Prove2me | Theorems.hex_8f.hex_92.Thm_GlobalTheory_PDivGroup_eq_zero_of_prime_smul_eq_zero
-- name    : GlobalTheory.PDivGroup.eq_zero_of_prime_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:05:34.458159+00:00
-- url     : https://prove2.me/theorems/8f927400-18b8-525c-870f-0256beadedf0
-- title:
--   PDiv Group: eq zero of prime smul eq zero
-- statement:
--   The PDiv Group construction uses the eq zero of prime smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigExtMapRelFrobCompRigOfOmega.lean#L70-L77

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.PDivGroup.eq_zero_of_prime_smul_eq_zero {G H : PDivGroup p R} {f : G ⟶ H}
    (e : (p : ℤ_[p]) • f = 0) : f = 0 := by sorry
