-- Prove2me | Theorems.hex_7b.hex_f0.Thm_GlobalTheory_LKCx_ClsReg_eq_zero_of_commute_of_pow_eq_zero
-- name    : GlobalTheory.LKCx.ClsReg.eq_zero_of_commute_of_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:12:36.911588+00:00
-- url     : https://prove2.me/theorems/7bf06228-f1d3-4432-a303-f887b1b40e75
-- title:
--   Cls Reg: eq zero of commute of pow eq zero
-- statement:
--   The Cls Reg construction uses the eq zero of commute of pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNilpotentCommuteSeparableMinpoly.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNilpotentCommuteSeparableMinpoly.lean#L9-L33

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_ce.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNilpotentCommuteSeparableMinpoly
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
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.ClsReg

theorem GlobalTheory.LKCx.ClsReg.eq_zero_of_commute_of_pow_eq_zero : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (y₀ : G.C),
    (minpoly G.F y₀).Separable →
    (minpoly G.F y₀).natDegree = G.n → ∀ x : G.C, Commute x y₀ → ∀ k : ℕ, x ^ k = 0 → x = 0 := by sorry
