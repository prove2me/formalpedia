-- Prove2me | Theorems.hex_b4.hex_af.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y__20ba73528fae
-- name    : P2M_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y__20ba73528fae
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:32.619038+00:00
-- url     : https://prove2.me/theorems/b4afab3f-8118-5ab0-a19d-440003312e6a
-- title:
--   P2 M Ground Theory Automorphic Arch Whittaker has Deriv At Wt y  20ba73528fae: P2 M Ground Theory Automorphic Arch Whittaker has Deriv At Wt y  20ba73528fae
-- statement:
--   The P2 M Ground Theory Automorphic Arch Whittaker has Deriv At Wt y  20ba73528fae construction uses the P2 M Ground Theory Automorphic Arch Whittaker has Deriv At Wt y  20ba73528fae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L484-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/HasDerivAtCompLog.lean#L484-L502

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

theorem P2M_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y__20ba73528fae {k : ℤ} {v : H} (hv : IsSm σ v) (hk : v ∈ weightSpace σ k) {α : ℂ}
    (hα : Lop σ (Rop σ v) = α • v) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Wt σ l (dπ σ lH v) (Real.log y / 2) / (2 * y))
      ((((θ ^ 2 : ℝ) : ℂ) + (-(θ * k) : ℂ) / y + ((k * (k + 2) + α) / 4) / y ^ 2) *
        Wt σ l v (Real.log y / 2)) y := by sorry

alias «GroundTheory».«Automorphic».«ArchWhittaker».«hasDerivAt_Wt_y'» := P2M_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y__20ba73528fae
