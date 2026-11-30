-- Prove2me | Theorems.hex_76.hex_a4.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_wronskian
-- name    : GroundTheory.Automorphic.ArchWhittaker.Wt_wronskian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:43:04.284363+00:00
-- url     : https://prove2.me/theorems/76a41398-cff2-51d8-87ff-7ccde5097395
-- title:
--   Arch Whittaker: Wt wronskian
-- statement:
--   The Arch Whittaker construction uses the Wt wronskian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L519-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L519-L543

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

theorem GroundTheory.Automorphic.ArchWhittaker.Wt_wronskian {l m : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
    (hl : hGL2.IsSmoothContinuous (πσ σ) l) (hm : hGL2.IsSmoothContinuous (πσ σ) m)
    {ψ : ℝ → ℂ} {θ : ℝ} (hθ : θ ≠ 0) (hψ : HasDerivAt ψ (I * θ) 0)
    (hWl : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
    (hWm : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ m (σ (nMat x) w) = ψ x * lT σ m w)
    {k : ℤ} {v : H} (hv : IsSm σ v) (hk : v ∈ weightSpace σ k) {α : ℂ}
    (hα : Lop σ (Rop σ v) = α • v) :
    Wt σ l v 0 * Wt σ m (dπ σ lH v) 0 - Wt σ l (dπ σ lH v) 0 * Wt σ m v 0 = 0 := by sorry
