-- Prove2me | Theorems.hex_90.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_iteratedLineDerivOp_mdir_apply
-- name    : GroundTheory.Automorphic.Sobolev.iteratedLineDerivOp_mdir_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:43.493716+00:00
-- url     : https://prove2.me/theorems/905c2c36-9df7-402a-aae4-64e2646c8ded
-- title:
--   Sobolev: iterated Line Deriv Op mdir apply
-- statement:
--   The Sobolev construction uses the iterated Line Deriv Op mdir apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L110-L112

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

theorem GroundTheory.Automorphic.Sobolev.iteratedLineDerivOp_mdir_apply (α : Fin n → ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) : (∂^{mdir α} φ) x = pderiv α φ x := by sorry
