-- Prove2me | Theorems.hex_bd.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_smooth_uFun_509cc27a5950
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_smooth_uFun_509cc27a5950
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T13:47:18.685436+00:00
-- url     : https://prove2.me/theorems/bda3bf98-1d5c-551e-b049-73728a289ca2
-- title:
--   P2 M Ground Theory Heights  Heights Targets Proj Pot Mass Eq smooth u Fun 509cc27a5950: P2 M Ground Theory Heights  Heights Targets Proj Pot Mass Eq smooth u Fun 509cc27a5950
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Proj Pot Mass Eq smooth u Fun 509cc27a5950 construction uses the P2 M Ground Theory Heights  Heights Targets Proj Pot Mass Eq smooth u Fun 509cc27a5950 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjPotMassEq.lean#L77-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PProjPotMassEq.lean#L77-L104

import Mathlib
import Definitions.hex_c0.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotMassEqGen
import Definitions.hex_fd.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PProjPotMassEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open scoped ContDiff
open GroundTheory.Heights₂.Heights.Targets.ProjPotMassEq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}
  {n : ℕ} {R : AnLogRes P J (n + 1)}

theorem P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_smooth_uFun_509cc27a5950 (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) {V : Set R.X}
    {BV : FinHolAtlas n V} (hH : HoloMap BV R.A Subtype.val)
    (hΨ : ∀ x ∈ V, Ψ (segre (R.lift x x)) ≠ 0) : BV.Smooth (uFun R Ψ V) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ProjPotMassEq».«smooth_uFun» := P2M_GroundTheory_Heights__Heights_Targets_ProjPotMassEq_smooth_uFun_509cc27a5950
