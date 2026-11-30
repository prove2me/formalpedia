-- Prove2me | Theorems.hex_89.hex_df.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergySwapHessian_fderiv_fderiv_comp_ddc6e6556568
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergySwapHessian_fderiv_fderiv_comp_ddc6e6556568
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:18:31.320876+00:00
-- url     : https://prove2.me/theorems/89df4864-12ef-4c16-bc39-087258d4675e
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Swap Hessian fderiv fderiv comp ddc6e6556568: P2 M Ground Theory Heights  Heights Chart Energy Swap Hessian fderiv fderiv comp ddc6e6556568
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Swap Hessian fderiv fderiv comp ddc6e6556568 construction uses the P2 M Ground Theory Heights  Heights Chart Energy Swap Hessian fderiv fderiv comp ddc6e6556568 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/ChartHessHolo.lean#L53-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/ChartHessHolo.lean#L53-L77

import Mathlib
import Definitions.hex_65.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartMassAffine
import Definitions.hex_de.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_ChartHessHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo Matrix Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.ChartEnergySwapHessian
open ChartMongeAmpereAffineInvariance
variable {D : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedSpace ℝ E']
  [IsScalarTower ℝ ℂ E']

theorem P2M_GroundTheory_Heights__Heights_ChartEnergySwapHessian_fderiv_fderiv_comp_ddc6e6556568 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : G → ℝ}
    {F : (Fin D → ℂ) → G} {y : Fin D → ℂ} (hg : ContDiffAt ℝ 2 g (F y)) (hF : ContDiffAt ℝ 2 F y)
    (u v : Fin D → ℂ) :
    fderiv ℝ (fderiv ℝ fun y' => g (F y')) y u v =
      fderiv ℝ (fderiv ℝ g) (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) +
        fderiv ℝ g (F y) (fderiv ℝ (fderiv ℝ F) y u v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergySwapHessian».«fderiv_fderiv_comp» := P2M_GroundTheory_Heights__Heights_ChartEnergySwapHessian_fderiv_fderiv_comp_ddc6e6556568
