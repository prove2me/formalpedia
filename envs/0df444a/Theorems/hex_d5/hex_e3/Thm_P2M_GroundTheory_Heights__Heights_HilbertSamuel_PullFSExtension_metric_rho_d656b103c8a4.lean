-- Prove2me | Theorems.hex_d5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_rho_d656b103c8a4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_rho_d656b103c8a4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:39.076958+00:00
-- url     : https://prove2.me/theorems/d5e314e5-c04e-59b2-93ac-a22b4fad54ed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension metric rho d656b103c8a4: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension metric rho d656b103c8a4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension metric rho d656b103c8a4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension metric rho d656b103c8a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L134-L135

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
variable {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_rho_d656b103c8a4 (e : Fin (D + 1) → Ix κ) (δ : ℝ) (z : Ix κ → ℂ) :
    (metric e δ).ρ z = Real.sqrt (normSqE z) * gfac δ (ratio e z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«metric_rho» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_metric_rho_d656b103c8a4
