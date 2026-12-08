-- Prove2me | Theorems.hex_c9.hex_20.Thm_Noba2018_Periodic_finite_arrival_mesh_correction_tendsto
-- name    : Noba2018.Periodic.finite_arrival_mesh_correction_tendsto
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:08.180515+00:00
-- url     : https://prove2.me/theorems/c9205fba-3f71-5c54-92c6-b76b636b3169
-- title:
--   Finite arrival mesh correction tendsto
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

private theorem finite_strictly_increasing_row_separated (T : ℕ → ℝ≥0) (hT : StrictMono T) (n : ℕ) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ i j, i < j → j ≤ n → d ≤ T j-T i := by
  have H (N : ℕ) : ∃ d : ℝ≥0, 0 < d ∧ ∀ i < N, d ≤ T (i+1)-T i := by
    induction N with
    | zero => exact ⟨1,zero_lt_one,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ N ih =>
      obtain ⟨d,hd,h⟩ := ih
      have hp : 0 < T (N+1)-T N := tsub_pos_of_lt (hT (Nat.lt_succ_self N))
      refine ⟨min d (T (N+1)-T N),lt_min hd hp,?_⟩
      intro i hi
      by_cases he : i = N
      · subst i
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i (by omega))
  obtain ⟨d,hd,h⟩ := H n
  exact ⟨d,hd,fun i j hij hj => (h i (hij.trans_le hj)).trans
    (tsub_le_tsub_right (hT.monotone (Nat.succ_le_of_lt hij)) _)⟩

private theorem right_closed_mesh_sum_reindex
    (u : ℕ → ℝ≥0) (hu : StrictMono u) (k N : ℕ)
    (T : ℕ → ℝ≥0) (c : ℕ → ℕ) (J : ℕ → ℝ)
    (hActive : ∀ j, T j ≤ u k ↔ j < N)
    (hCell : ∀ j < N, c j < k ∧ u (c j) < T j ∧ T j ≤ u (c j+1))
    (hInj : ∀ i < N, ∀ j < N, c i = c j → i = j)
    (hZero : ∀ i, (¬∃ j, u i < T j ∧ T j ≤ u (i+1)) → J i = 0) :
    (∑ i ∈ Finset.range k, J i) = ∑ j ∈ Finset.range N, J (c j) := by
  let A := (Finset.range N).image c
  have hsub : A ⊆ Finset.range k := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi
    exact Finset.mem_range.2 (hCell j (Finset.mem_range.1 hj)).1
  have H (i : ℕ) (hi : i ∈ Finset.range k) (hin : i ∉ A) : J i = 0 := by
    apply hZero
    rintro ⟨j,hjL,hjU⟩
    have hj : j < N := (hActive j).1
      (hjU.trans (hu.monotone (Nat.succ_le_of_lt (Finset.mem_range.1 hi))))
    obtain ⟨hc,hcL,hcU⟩ := hCell j hj
    have he : c j = i := by
      rcases lt_trichotomy (c j) i with h|h|h
      · exact False.elim (not_lt_of_ge (hcU.trans (hu.monotone (Nat.succ_le_of_lt h))) hjL)
      · exact h
      · exact False.elim (not_lt_of_ge (hjU.trans (hu.monotone (Nat.succ_le_of_lt h))) hcL)
    exact hin (Finset.mem_image.2 ⟨j,Finset.mem_range.2 hj,he⟩)
  calc
    _ = ∑ i ∈ A, J i := (Finset.sum_subset hsub H).symm
    _ = _ := Finset.sum_image (fun i hi j hj hij =>
      hInj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij)

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.finite_arrival_mesh_correction_tendsto (T : ℕ → ℝ≥0) (hpos : ∀ j, 0 < T j) (hT : StrictMono T) (θ : ℝ≥0)
    (N : ℕ) (hN : ∀ j, T j ≤ θ ↔ j < N)
    (u : ℕ → ℕ → ℝ≥0) (K : ℕ → ℕ) (hCover : ∀ m, θ ≤ u m (K m))
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0)) (hWidth : ∀ m i, u m (i+1) ≤ u m i+Δ m)
    (J : ℕ → ℕ → ℝ) (Z : ℕ → ℝ)
    (hZero : ∀ m i, (¬∃ j, u m i < T j ∧ T j ≤ u m (i+1)) → J m i = 0)
    (hIndividual : ∀ j < N, ∀ c : ℕ → ℕ,
      Tendsto (fun m => u m (c m)) atTop (𝓝[<] (T j)) →
      Tendsto (fun m => u m (c m+1)) atTop (𝓝[Ici (T j)] (T j)) →
      Tendsto (fun m => J m (c m)) atTop (𝓝 (Z j))) :
    Tendsto (fun m => ∑ i ∈ Finset.range
      (rightMeshIndex (u m) θ ⟨K m,hCover m⟩), J m i) atTop
      (𝓝 (∑ j ∈ Finset.range N, Z j)) := by sorry
