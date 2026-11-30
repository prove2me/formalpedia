-- Prove2me | Theorems.hex_bc.hex_09.Thm_GlobalTheory_Proof_theta_zero_one_lower_vanish_thetaZeroOne_lower_eq_zero
-- name    : GlobalTheory.Proof.theta_zero_one_lower_vanish.thetaZeroOne_lower_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:02:11.779832+00:00
-- url     : https://prove2.me/theorems/bc09bd6a-48b4-54a4-bca4-71eb3d22c1fb
-- title:
--   theta zero one lower vanish: theta Zero One lower eq zero
-- statement:
--   The theta zero one lower vanish construction uses the theta Zero One lower eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaZeroOneLowerVanish.lean#L50-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaZeroOneLowerVanish.lean#L50-L88

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_ab.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaZeroOneLowerVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
noncomputable section
open GlobalTheory.Proof.theta_zero_one_lower_vanish

theorem GlobalTheory.Proof.theta_zero_one_lower_vanish.thetaZeroOne_lower_eq_zero :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y, ∀ k l η, k < l → thetaZeroOne e y η l k = 0 := by sorry
