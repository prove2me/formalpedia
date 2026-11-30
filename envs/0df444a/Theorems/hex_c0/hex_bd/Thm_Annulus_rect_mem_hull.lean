-- Prove2me | Theorems.hex_c0.hex_bd.Thm_Annulus_rect_mem_hull
-- name    : Annulus.rect_mem_hull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:14.685608+00:00
-- url     : https://prove2.me/theorems/c0bd96b5-84c9-5ac1-ba67-fb88b9335abb
-- title:
--   Annulus: rect mem hull
-- statement:
--   Lemma 4.6 (rectangle inside the hull).
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L176-L290
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L176-L290

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
set_option maxHeartbeats 1000000

theorem Annulus.rect_mem_hull {P Q : Plank} (hP : |P.mid| ≤ 7 / 100 * kRho) (hQ : |Q.mid| ≤ 3 / 4 * kRho)
    {c : Plane} (hcP : c ∈ P.centerLine) (hcQ : c ∈ Q.centerLine)
    (hs : 0 < |inner ℝ (J P.n) Q.n|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u v : ℝ, |u| ≤ 3 / 5 * kRho → 0 ≤ v →
      v ≤ 11 / 100 * kRho * |inner ℝ (J P.n) Q.n| →
      P.mid • P.n + u • J P.n + (σ * v) • P.n ∈ hull P Q := by sorry
