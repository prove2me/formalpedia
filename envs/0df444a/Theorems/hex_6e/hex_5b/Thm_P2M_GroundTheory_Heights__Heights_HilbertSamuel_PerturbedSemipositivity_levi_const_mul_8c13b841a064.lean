-- Prove2me | Theorems.hex_6e.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_levi_const_mul_8c13b841a064
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_levi_const_mul_8c13b841a064
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:55.342942+00:00
-- url     : https://prove2.me/theorems/6e5b60a1-03a5-4fd0-94d2-020e761dfa29
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity levi const mul 8c13b841a064: P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity levi const mul 8c13
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity levi const mul 8c13b841a064 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity levi const mul 8c13b841a064 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbSemipos.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbSemipos.lean#L32-L39

import Mathlib
import Definitions.hex_ac.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbSemipos
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_75.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineLevi
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PerturbedSemipositivity
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_levi_const_mul_8c13b841a064 {f : ((Σ k, ι k) → ℂ) → ℝ} {z : (Σ k, ι k) → ℂ} (c : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (w : (Σ k, ι k) → ℂ) :
    ReciprocityTheory.AnForm.levi (fun y => c * f y) z w = c * ReciprocityTheory.AnForm.levi f z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PerturbedSemipositivity».«levi_const_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_levi_const_mul_8c13b841a064
