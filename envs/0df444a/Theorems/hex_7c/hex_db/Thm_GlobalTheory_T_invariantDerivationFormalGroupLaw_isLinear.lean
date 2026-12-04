-- Prove2me | Theorems.hex_7c.hex_db.Thm_GlobalTheory_T_invariantDerivationFormalGroupLaw_isLinear
-- name    : GlobalTheory.T.invariantDerivationFormalGroupLaw_isLinear
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:10:57.441637+00:00
-- url     : https://prove2.me/theorems/7cdbeaab-169b-5eeb-b087-986e58424ad2
-- title:
--   T: invariant Derivation Formal Group Law is Linear
-- statement:
--   The T construction uses the invariant Derivation Formal Group Law is Linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDerivationFormalGroupLawIsLinearStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantDerivationFormalGroupLawIsLinearStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinear
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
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

theorem GlobalTheory.T.invariantDerivationFormalGroupLaw_isLinear : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ u : Fin d → R, (∀ F G : MvPowerSeries (Fin d) R, invDer μ u (F + G) = invDer μ u F + invDer μ u G) ∧ (∀ (a : R) (F : MvPowerSeries (Fin d) R), invDer μ u (a • F) = a • invDer μ u F) ∧ ∀ a : R, invDer μ u (C a) = 0 := by sorry
