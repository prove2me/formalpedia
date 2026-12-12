-- Prove2me | Theorems.hex_4e.hex_c0.Thm_AdaptiveRefresh_Main_Reduction_weighted_contraction_pullback
-- name    : AdaptiveRefresh.Main.Reduction.weighted_contraction_pullback
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T00:25:22.189205+00:00
-- url     : https://prove2.me/theorems/4ec00fe0-70d7-5f0f-af66-b160a80c144c
-- title:
--   Spectral energy of a weighted contraction pullback
-- statement:
--   Fix a vertex potential and a representative for each vertex. Suppose each vertex has a positive-weight path to its representative, with resistance at most R and energy at most the common heavy energy C. Given the stated bound on the total light-edge weight in each graph, a relative approximation on representatives transfers to the original endpoints with the displayed factors. This gives a pointwise inequality for Laplacian forms when the hypotheses hold for every potential.
-- source:
--   https://arxiv.org/pdf/0808.4134#page=37

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false
open scoped BigOperators

theorem AdaptiveRefresh.Main.Reduction.weighted_contraction_pullback {V ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (x : V → ℝ) (rep : V → V) (u v : ι → V) (u' v' : κ → V)
    (w : ι → ℝ) (w' : κ → ℝ) (C R ε δ : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ i ∈ t, 0 ≤ w' i)
    (length : V → ℕ) (path : ∀ z, Fin (length z + 1) → V)
    (weight : ∀ z, Fin (length z) → ℝ)
    (hstart : ∀ z, path z 0 = z) (hfinish : ∀ z, path z (Fin.last (length z)) = rep z)
    (hweight : ∀ z i, 0 < weight z i)
    (hres : ∀ z, (∑ i : Fin (length z), (weight z i)⁻¹) ≤ R)
    (hpath : ∀ z, (∑ i : Fin (length z),
      weight z i * (x (path z i.succ) - x (path z i.castSucc)) ^ 2) ≤ C)
    (hscale : 4 * R * (∑ i ∈ s, w i) ≤ δ ^ 2 / (1 + δ))
    (hscale' : 4 * R * (∑ i ∈ t, w' i) ≤ δ ^ 2 / (1 + δ)) :
    let a := fun i => x (u i) - x (v i)
    let b := fun i => x (rep (u i)) - x (rep (v i))
    let f := fun i => x (u' i) - x (v' i)
    let g := fun i => x (rep (u' i)) - x (rep (v' i))
    (1 - ε) * (∑ i ∈ s, w i * b i ^ 2) ≤ (∑ i ∈ t, w' i * g i ^ 2) →
    (∑ i ∈ t, w' i * g i ^ 2) ≤ (1 + ε) * (∑ i ∈ s, w i * b i ^ 2) →
    (1 - ε) * (C + ∑ i ∈ s, w i * a i ^ 2) ≤
        (1 + δ) ^ 2 * (C + ∑ i ∈ t, w' i * f i ^ 2) ∧
      C + (∑ i ∈ t, w' i * f i ^ 2) ≤
        (1 + ε) * (1 + δ) ^ 2 * (C + ∑ i ∈ s, w i * a i ^ 2) := by sorry
