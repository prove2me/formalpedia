-- Prove2me | Theorems.hex_be.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_contDiffAt_log_h_94a7085e63d1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_contDiffAt_log_h_94a7085e63d1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:14.240021+00:00
-- url     : https://prove2.me/theorems/be2f84b6-2893-504a-abba-a631f6cb6298
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity cont Diff At log h 94a7085e63d1: P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity cont Diff At lo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity cont Diff At log h 94a7085e63d1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Perturbed Semipositivity cont Diff At log h 94a7085e63d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbSemipos.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPerturbSemipos.lean#L27-L30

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_contDiffAt_log_h_94a7085e63d1 (A : HermLine ι) (hA : IsSmoothHerm A) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) : ContDiffAt ℝ 2 (fun y => Real.log (A.h y)) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PerturbedSemipositivity».«contDiffAt_log_h» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedSemipositivity_contDiffAt_log_h_94a7085e63d1
