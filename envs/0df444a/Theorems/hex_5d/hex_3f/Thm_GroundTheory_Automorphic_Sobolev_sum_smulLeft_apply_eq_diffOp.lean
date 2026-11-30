-- Prove2me | Theorems.hex_5d.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_sum_smulLeft_apply_eq_diffOp
-- name    : GroundTheory.Automorphic.Sobolev.sum_smulLeft_apply_eq_diffOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:49.667422+00:00
-- url     : https://prove2.me/theorems/5d3f19ec-d9c9-57b8-a61e-d97c25853f49
-- title:
--   Sobolev: sum smul Left apply eq diff Op
-- statement:
--   The Sobolev construction uses the sum smul Left apply eq diff Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L297-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L297-L306

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.sum_smulLeft_apply_eq_diffOp (A : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {x : EuclideanSpace ℝ (Fin n)} (hb : ∀ α ∈ A, b α x = a α x) :
    (∑ α ∈ A, SchwartzMap.smulLeftCLM ℂ (b α : EuclideanSpace ℝ (Fin n) → ℂ) (∂^{mdir α} φ)) x =
      diffOp A a φ x := by sorry
