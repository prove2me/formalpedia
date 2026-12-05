-- Prove2me | Theorems.hex_94.hex_21.Thm_GlobalTheory_T_isQuasiLogarithmModIdeal_top_linearCombination
-- name    : GlobalTheory.T.isQuasiLogarithmModIdeal_top_linearCombination
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:36:54.618483+00:00
-- url     : https://prove2.me/theorems/94210b00-41ef-5e17-8f98-6b1a9038ba8f
-- title:
--   T: is Quasi Logarithm Mod Ideal top linear Combination
-- statement:
--   The T construction uses the is Quasi Logarithm Mod Ideal top linear Combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsQuasiLogarithmModIdealTopLinearCombinationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsQuasiLogarithmModIdealTopLinearCombinationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiLogarithmModIdealTopLinearCombination
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_1b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiLogarithmModIdealTopLinearCombinationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isQuasiLogarithmModIdeal_top_linearCombination : ∀ (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O) (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (ι : Type) [Fintype ι] (e : ι → MvPowerSeries (Fin d) Q), (∀ i, QL μ ⊤ (e i)) → ∀ w : ι → B, QL μ ⊤ (comb w e) := by sorry
