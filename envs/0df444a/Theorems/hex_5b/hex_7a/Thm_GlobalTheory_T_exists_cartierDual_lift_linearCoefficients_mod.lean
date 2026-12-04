-- Prove2me | Theorems.hex_5b.hex_7a.Thm_GlobalTheory_T_exists_cartierDual_lift_linearCoefficients_mod
-- name    : GlobalTheory.T.exists_cartierDual_lift_linearCoefficients_mod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:41:27.804239+00:00
-- url     : https://prove2.me/theorems/5b7ac6e6-7b8a-5865-9bd9-eec81d147381
-- title:
--   T: exists cartier Dual lift linear Coefficients mod
-- statement:
--   The T construction uses the exists cartier Dual lift linear Coefficients mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartierDualLiftLinearCoefficientsModStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartierDualLiftLinearCoefficientsModStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f1.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDualLiftLinearCoefficientsMod
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_2f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierDualLiftLinearCoefficientsModStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_cartierDual_lift_linearCoefficients_mod : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (m : Ideal O), (p : O) ∈ m → ∃ n : ℕ, ∀ u : Fin d → O, ∃ φ : G.dual.A n, ∀ F, φ (c.ev n F) - ∑ i, u i * lin F i ∈ m := by sorry
