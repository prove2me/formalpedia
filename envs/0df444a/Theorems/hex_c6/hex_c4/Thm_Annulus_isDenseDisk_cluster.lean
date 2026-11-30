-- Prove2me | Theorems.hex_c6.hex_c4.Thm_Annulus_isDenseDisk_cluster
-- name    : Annulus.isDenseDisk_cluster
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:03.521042+00:00
-- url     : https://prove2.me/theorems/c6c49814-ade0-5dd7-8401-2894f8fa9af9
-- title:
--   Annulus: is Dense Disk cluster
-- statement:
--   Criterion 2: at least `12 s / w` planks pass within `s` of `z`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L163-L206
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/DenseDisk.lean#L163-L206

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]

theorem Annulus.isDenseDisk_cluster (P : ι → Plank) {w : ℝ} (hw0 : 0 < w)
    {z : Plane} {s : ℝ} (hs : 2 * w ≤ s) (T : Finset ι) (ν : ι → Plane)
    (hν : ∀ i ∈ T, ‖ν i‖ = 1) (o : ι → ℝ)
    (hband : ∀ i ∈ T, ∀ x : Plane, o i ≤ inner ℝ x (ν i) → inner ℝ x (ν i) ≤ o i + w / 2 →
      x ∈ (P i).carrier)
    (hzo : ∀ i ∈ T, |inner ℝ z (ν i) - o i| ≤ s) (hT : 12 * s / w ≤ T.card)
    (hD : ball z (2 * s) ⊆ unitDisk) : IsDenseDisk P kDelta z (2 * s) := by sorry
