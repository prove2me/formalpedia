-- Prove2me | Theorems.hex_bc.hex_dc.Thm_GlobalTheory_aeval_eq_zero_of_mul_self_eq_zero_of_similitude
-- name    : GlobalTheory.aeval_eq_zero_of_mul_self_eq_zero_of_similitude
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:29:36.914244+00:00
-- url     : https://prove2.me/theorems/bcdcd8c5-4313-598e-9c45-5f1ab799a414
-- title:
--   Global Theory: aeval eq zero of mul self eq zero of similitude
-- statement:
--   The Global Theory construction uses the aeval eq zero of mul self eq zero of similitude property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalEqZeroOfSqEqZeroOfPosDefSimilitude.lean#L33-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalEqZeroOfSqEqZeroOfPosDefSimilitude.lean#L33-L93

import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalEqZeroOfSqEqZeroOfPosDefSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
open GlobalTheory
open Polynomial

theorem GlobalTheory.aeval_eq_zero_of_mul_self_eq_zero_of_similitude :
    ∀ (n : ℕ) (H M : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), H.PosDef → 0 < s →
      Mᴴ * H * M = (s : ℂ) • H → ∀ P : Polynomial ℂ,
        Polynomial.aeval M P * Polynomial.aeval M P = 0 → Polynomial.aeval M P = 0 := by sorry
