-- Prove2me | Theorems.hex_98.hex_b7.Thm_GlobalTheory_T_cartierDual_convPow_primePow_apply_pow
-- name    : GlobalTheory.T.cartierDual_convPow_primePow_apply_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:45:24.957991+00:00
-- url     : https://prove2.me/theorems/98b7ac4c-dce7-58b1-89c4-ffb9a5b81ea0
-- title:
--   T: cartier Dual conv Pow prime Pow apply pow
-- statement:
--   The T construction uses the cartier Dual conv Pow prime Pow apply pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualConvPowPrimePowApplyPowStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualConvPowPrimePowApplyPowStatement.lean#L8-L9

import Mathlib
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPow
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_b4.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cartierDual_convPow_primePow_apply_pow : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n r : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n), (χ ^ p ^ r) (a ^ p ^ r) = χ (mulBy R (G.A n) (p ^ r) a) ^ p ^ r := by sorry
