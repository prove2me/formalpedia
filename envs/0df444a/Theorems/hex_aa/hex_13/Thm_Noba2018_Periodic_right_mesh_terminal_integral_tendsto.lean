-- Prove2me | Theorems.hex_aa.hex_13.Thm_Noba2018_Periodic_right_mesh_terminal_integral_tendsto
-- name    : Noba2018.Periodic.right_mesh_terminal_integral_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:24.240595+00:00
-- url     : https://prove2.me/theorems/aa13bdd7-0e68-5db1-9355-14820593f952
-- title:
--   Right mesh terminal integral tendsto
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Theorems.hex_43.hex_38.Thm_Noba2018_Periodic_right_closed_cell_endpoints_tendsto

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem exists_uniform_positive_horizon_mesh (H : ℝ≥0) (hH : 0 < H) :
    ∃ (Δ : ℕ → ℝ≥0) (u : ℕ → ℕ → ℝ≥0),
      Tendsto Δ atTop (𝓝 0) ∧ (∀ m, 0 < Δ m) ∧
      (∀ m, StrictMono (u m)) ∧ (∀ m, u m 0 = 0) ∧
      (∀ m i, u m (i+1) = u m i+Δ m) ∧ (∀ m, u m (m+1) = H) ∧
      (∀ m t, ∃ i, t ≤ u m i) := by
  let Δ := fun m : ℕ => H/((m+1 : ℕ) : ℝ≥0)
  let u := fun (m i : ℕ) => (i : ℝ≥0)*Δ m
  have hD (m : ℕ) : 0 < Δ m := div_pos hH (by positivity)
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    have H' := (tendsto_const_div_atTop_nhds_zero_nat (H : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    simpa [Δ,Function.comp_def] using H'
  refine ⟨Δ,u,hΔ,hD,?_,?_,?_,?_,?_⟩
  · intro m i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (hD m)
  · intro m
    simp [u]
  · intro m i
    simp [u,Nat.cast_succ,add_mul]
  · intro m
    have hm : ((m.succ : ℕ) : ℝ≥0) ≠ 0 := by positivity
    dsimp [u,Δ]
    exact mul_div_cancel₀ _ (show ((m+1 : ℕ) : ℝ≥0) ≠ 0 by positivity)
  · intro m t
    obtain ⟨i,hi⟩ := exists_nat_ge (t/Δ m)
    exact ⟨i,(div_le_iff₀ (hD m)).1 hi⟩

theorem expected_three_term_stopped_grid_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E D J : ℕ → Ω → ℝ) (e d j : Ω → ℝ) (v₀ : ℝ)
    (hD : ∀ m, Integrable (D m) P) (hJ : ∀ m, Integrable (J m) P)
    (hEq : ∀ m, ∀ᵐ ω ∂P, E m ω = v₀ + D m ω + J m ω)
    (hElim : Tendsto (fun m => ∫ ω, E m ω ∂P) atTop (𝓝 (∫ ω, e ω ∂P)))
    (hDlim : Tendsto (fun m => ∫ ω, D m ω ∂P) atTop (𝓝 (∫ ω, d ω ∂P)))
    (hJlim : Tendsto (fun m => ∫ ω, J m ω ∂P) atTop (𝓝 (∫ ω, j ω ∂P))) :
    (∫ ω, e ω ∂P) = v₀ + (∫ ω, d ω ∂P) + (∫ ω, j ω ∂P) := by
  have H (m : ℕ) : (∫ ω, E m ω ∂P) =
      v₀ + (∫ ω, D m ω ∂P) + (∫ ω, J m ω ∂P) := by
    rw [integral_congr_ae (hEq m)]
    change (∫ ω, (((fun _ : Ω => v₀) + D m) + J m) ω ∂P) = _
    rw [integral_add' ((integrable_const v₀).add (hD m)) (hJ m),
      integral_add' (integrable_const v₀) (hD m), integral_const]
    simp
  exact tendsto_nhds_unique hElim (((tendsto_const_nhds.add hDlim).add hJlim).congr
    (fun m => (H m).symm))

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.right_mesh_terminal_integral_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (θ : Ω → ℝ≥0) (U : ℝ≥0 → Ω → ℝ)
    (hU : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (w : ℝ → ℝ) (hw : Continuous w)
    (M q : ℝ) (hM : ∀ y, ‖w y‖ ≤ M) (hq : 0 ≤ q)
    (u : ℕ → ℕ → ℝ≥0) (K : ℕ → ℕ)
    (hCover : ∀ m ω, θ ω ≤ u m (K m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m)
    (hStepMeas : ∀ m, AEStronglyMeasurable (fun ω =>
      let t := u m (rightMeshIndex (u m) (θ ω) ⟨K m,hCover m ω⟩)
      Real.exp (-q*(t : ℝ)) * w (U t ω)) P) :
    Tendsto (fun m => ∫ ω,
      let t := u m (rightMeshIndex (u m) (θ ω) ⟨K m,hCover m ω⟩)
      Real.exp (-q*(t : ℝ)) * w (U t ω) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-q*(θ ω : ℝ)) * w (U (θ ω) ω) ∂P)) := by sorry
