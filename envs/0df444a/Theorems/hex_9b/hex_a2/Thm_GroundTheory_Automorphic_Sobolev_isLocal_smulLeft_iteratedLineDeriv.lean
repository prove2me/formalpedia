-- Prove2me | Theorems.hex_9b.hex_a2.Thm_GroundTheory_Automorphic_Sobolev_isLocal_smulLeft_iteratedLineDeriv
-- name    : GroundTheory.Automorphic.Sobolev.isLocal_smulLeft_iteratedLineDeriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:55.178175+00:00
-- url     : https://prove2.me/theorems/9ba23d71-72ca-4600-bfd9-ec997d0a129d
-- title:
--   Sobolev: is Local smul Left iterated Line Deriv
-- statement:
--   The Sobolev construction uses the is Local smul Left iterated Line Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L156-L160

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

theorem GroundTheory.Automorphic.Sobolev.isLocal_smulLeft_iteratedLineDeriv (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {k : ℕ}
    (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    IsLocal (smulLeftCLM ℂ (χ : EuclideanSpace ℝ (Fin n) → ℂ) ∘L
      iteratedLineDerivOpCLM ℂ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) w) := by sorry
