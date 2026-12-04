-- Prove2me | Theorems.hex_b1.hex_cd.Thm_GlobalTheory_SurjTens_pushVars_coe
-- name    : GlobalTheory.SurjTens.pushVars_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:16.342896+00:00
-- url     : https://prove2.me/theorems/b1cd6859-1b21-5bfe-b8f6-8634bc7b5a43
-- title:
--   Surj Tens: push Vars coe
-- statement:
--   The Surj Tens construction uses the push Vars coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveEvalTmul.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveEvalTmul.lean#L53-L60

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_b2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveEvalTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SurjTens
variable {O σ ι : Type} [CommRing O]

theorem GlobalTheory.SurjTens.pushVars_coe {j : σ → ι} (hj : Function.Injective j) (P : MvPolynomial σ O) :
    pushVars j (P : MvPowerSeries σ O) = ((MvPolynomial.rename j P : MvPolynomial ι O) : MvPowerSeries ι O) := by sorry
