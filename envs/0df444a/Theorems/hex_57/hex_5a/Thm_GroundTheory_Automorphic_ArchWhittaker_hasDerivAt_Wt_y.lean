-- Prove2me | Theorems.hex_57.hex_5a.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y
-- name    : GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_Wt_y
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:12:21.857825+00:00
-- url     : https://prove2.me/theorems/575af040-7d2e-5e10-901b-df61938d5d1d
-- title:
--   Arch Whittaker: has Deriv At Wt y
-- statement:
--   The Arch Whittaker construction uses the has Deriv At Wt y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L504-L507
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L504-L507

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
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
variable {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
  (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {θ : ℝ} (hψ : HasDerivAt ψ (I * θ) 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW

theorem GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_Wt_y {v : H} (hv : IsSm σ v) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Wt σ l v (Real.log y / 2))
      (Wt σ l (dπ σ lH v) (Real.log y / 2) / (2 * y)) y := by sorry
