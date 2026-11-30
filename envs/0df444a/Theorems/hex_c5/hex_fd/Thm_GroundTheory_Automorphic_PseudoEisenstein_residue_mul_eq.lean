-- Prove2me | Theorems.hex_c5.hex_fd.Thm_GroundTheory_Automorphic_PseudoEisenstein_residue_mul_eq
-- name    : GroundTheory.Automorphic.PseudoEisenstein.residue_mul_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:47:41.396912+00:00
-- url     : https://prove2.me/theorems/c5fd1bd2-b93e-5396-9ff4-dea52b64b50a
-- title:
--   Pseudo Eisenstein: residue mul eq
-- statement:
--   The Pseudo Eisenstein construction uses the residue mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/InnerProductParamHolo.lean#L90-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/InnerProductParamHolo.lean#L90-L102

import Mathlib
import Definitions.hex_33.hex_69.Def_GroundTheory_GlobalFields_ComplexMultiplication_Residue
import Definitions.hex_5e.hex_cd.Def_GroundTheory_AutomorphicForms_GL2_InnerProductParamHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.PseudoEisenstein
open GroundTheory.Global.Elliptic

theorem GroundTheory.Automorphic.PseudoEisenstein.residue_mul_eq {Φ H u : ℂ → ℂ} {p c : ℂ} (hH : AnalyticAt ℂ H p) (hu : AnalyticAt ℂ u p)
    (hΦ : Φ =ᶠ[𝓝[≠] p] fun z => c * (z - p)⁻¹ + u z) :
    residue (fun z => H z * Φ z) p = H p * c := by sorry
