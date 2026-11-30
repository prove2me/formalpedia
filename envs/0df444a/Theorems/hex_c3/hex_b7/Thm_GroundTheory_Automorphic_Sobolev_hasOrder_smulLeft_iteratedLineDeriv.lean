-- Prove2me | Theorems.hex_c3.hex_b7.Thm_GroundTheory_Automorphic_Sobolev_hasOrder_smulLeft_iteratedLineDeriv
-- name    : GroundTheory.Automorphic.Sobolev.hasOrder_smulLeft_iteratedLineDeriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:48.356939+00:00
-- url     : https://prove2.me/theorems/c3b711be-f08c-4173-a3aa-8a02d81e677b
-- title:
--   Sobolev: has Order smul Left iterated Line Deriv
-- statement:
--   The Sobolev construction uses the has Order smul Left iterated Line Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L150-L154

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

theorem GroundTheory.Automorphic.Sobolev.hasOrder_smulLeft_iteratedLineDeriv (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {k : ℕ}
    (w : Fin k → EuclideanSpace ℝ (Fin n)) {m : ℝ} (hk : (k : ℝ) ≤ m) :
    HasOrder (smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
      iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) w) m := by sorry
