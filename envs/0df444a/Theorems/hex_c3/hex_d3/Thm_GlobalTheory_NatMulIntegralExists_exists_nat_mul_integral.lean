-- Prove2me | Theorems.hex_c3.hex_d3.Thm_GlobalTheory_NatMulIntegralExists_exists_nat_mul_integral
-- name    : GlobalTheory.NatMulIntegralExists.exists_nat_mul_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:01:51.505883+00:00
-- url     : https://prove2.me/theorems/c3d3142c-7bcc-412b-98c5-f69a5de4675f
-- title:
--   Nat Mul Integral Exists: exists nat mul integral
-- statement:
--   The Nat Mul Integral Exists construction uses the exists nat mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIntegral.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsNatMulIntegral.lean#L7-L21

import Mathlib
import Definitions.hex_70.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMulIntegralExists
open NumberField

theorem GlobalTheory.NatMulIntegralExists.exists_nat_mul_integral {E : Type} [Field E] [NumberField E] (a : E) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : E) * a) := by sorry
