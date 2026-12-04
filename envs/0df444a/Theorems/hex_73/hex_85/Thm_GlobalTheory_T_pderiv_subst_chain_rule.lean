-- Prove2me | Theorems.hex_73.hex_85.Thm_GlobalTheory_T_pderiv_subst_chain_rule
-- name    : GlobalTheory.T.pderiv_subst_chain_rule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:56:33.045957+00:00
-- url     : https://prove2.me/theorems/7385245c-defe-5a33-a38d-248abe03573d
-- title:
--   T: pderiv subst chain rule
-- statement:
--   The T construction uses the pderiv subst chain rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivSubstChainRuleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PderivSubstChainRuleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivSubstChainRule
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivSubstChainRuleStatement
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

theorem GlobalTheory.T.pderiv_subst_chain_rule : ∀ {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ] (a : σ → MvPowerSeries τ R), (∀ s, constantCoeff (a s) = 0) → ∀ (f : MvPowerSeries σ R) (k : τ), pderiv R k (subst a f) = ∑ j, subst a (pderiv R j f) * pderiv R k (a j) := by sorry
