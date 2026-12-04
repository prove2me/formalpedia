-- Prove2me | Theorems.hex_8d.hex_88.Thm_GlobalTheory_EvRes_constantCoeff_cont
-- name    : GlobalTheory.EvRes.constantCoeff_cont
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:43:25.175519+00:00
-- url     : https://prove2.me/theorems/8d8863be-2396-5786-a47e-648485bf70a6
-- title:
--   Ev Res: constant Coeff cont
-- statement:
--   The Ev Res construction uses the constant Coeff cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvResCounitCompat.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvResCounitCompat.lean#L37-L42

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_4b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfFiniteProjectiveAlgebra
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvResCounitCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.EvRes

theorem GlobalTheory.EvRes.constantCoeff_cont {σ O : Type} [CommRing O] (p : ℕ) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ f : MvPowerSeries σ O, (∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0) →
      (p : O) ^ m ∣ constantCoeff f := by sorry
