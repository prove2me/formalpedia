-- Prove2me | Theorems.hex_b0.hex_02.Thm_GlobalTheory_Proof_theta_zero_one_lower_vanish_inv_mul_upper
-- name    : GlobalTheory.Proof.theta_zero_one_lower_vanish.inv_mul_upper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:02:10.080253+00:00
-- url     : https://prove2.me/theorems/b002bdd8-c9de-5033-ac7c-bd517501c503
-- title:
--   theta zero one lower vanish: inv mul upper
-- statement:
--   The theta zero one lower vanish construction uses the inv mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaZeroOneLowerVanish.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaZeroOneLowerVanish.lean#L21-L36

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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.theta_zero_one_lower_vanish
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : ℕ}

theorem GlobalTheory.Proof.theta_zero_one_lower_vanish.inv_mul_upper (A e : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det)
    (hmem : ∀ i, (fun a => e a i) ∈ Submodule.span ℂ {v : Fin n → ℂ | ∃ j ≤ i, v = fun a => A a j}) :
    (A⁻¹ * e).BlockTriangular id := by sorry
