-- Prove2me | Theorems.hex_a8.hex_ca.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lE_7dcc62e10634
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lE_7dcc62e10634
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:22.954525+00:00
-- url     : https://prove2.me/theorems/a8ca02e1-2e3d-59ad-b269-20de6b33d3a9
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker Wt d  l E 7dcc62e10634: P2 M Ground Theory Automorphic Arch Whittaker Wt d  l E 7dcc62e10634
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker Wt d  l E 7dcc62e10634 construction uses the P2 M Ground Theory Automorphic Arch Whittaker Wt d  l E 7dcc62e10634 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L113-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L113-L124

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
variable (l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ)
variable {σ l}
variable (σ l)
variable {σ l}

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lE_7dcc62e10634 (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {β : ℂ}
    (hψ : HasDerivAt ψ β 0)
    (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
    {u : H} (hu : IsSm σ u) (t : ℝ) :
    Wt σ l (dπ σ lE u) t = β * Real.exp (2 * t) * Wt σ l u t := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«Wt_dπ_lE» := P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lE_7dcc62e10634
