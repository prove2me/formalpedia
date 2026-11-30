-- Prove2me | Theorems.hex_61.hex_ad.Thm_GlobalTheory_T_eq_zero_of_nilpotent_commute_separable_minpoly
-- name    : GlobalTheory.T.eq_zero_of_nilpotent_commute_separable_minpoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:58:01.850127+00:00
-- url     : https://prove2.me/theorems/61adbd7e-163a-55d3-9af8-ee6aaeed0812
-- title:
--   T: eq zero of nilpotent commute separable minpoly
-- statement:
--   The T construction uses the eq zero of nilpotent commute separable minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNilpotentCommuteSeparableMinpolyStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNilpotentCommuteSeparableMinpolyStatement.lean#L9-L11

import Mathlib
import Definitions.hex_ce.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNilpotentCommuteSeparableMinpoly
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_d2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNilpotentCommuteSeparableMinpolyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_nilpotent_commute_separable_minpoly : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (y₀ : G.C), (minpoly G.F y₀).Separable →
    (minpoly G.F y₀).natDegree = G.n → ∀ x : G.C, Commute x y₀ → ∀ k : ℕ, x ^ k = 0 → x = 0 := by sorry
