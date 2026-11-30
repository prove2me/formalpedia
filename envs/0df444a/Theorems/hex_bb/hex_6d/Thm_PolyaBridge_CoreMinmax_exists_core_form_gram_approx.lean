-- Prove2me | Theorems.hex_bb.hex_6d.Thm_PolyaBridge_CoreMinmax_exists_core_form_gram_approx
-- name    : PolyaBridge.CoreMinmax.exists_core_form_gram_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:30:28.494599+00:00
-- url     : https://prove2.me/theorems/bb6d6faf-a2cc-5d69-a6f3-c9e085d99247
-- title:
--   Core Minmax: exists core form gram approx
-- statement:
--   Gram approximation for the actual energy form, independently of the norm on `V`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5275-L5303
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5275-L5303

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CoreMinmax.exists_core_form_gram_approx (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (S : Submodule ℝ V) (hS : Dense (S : Set V))
    {n : ℕ} (u : Fin n → V) (hu : LinearIndependent ℝ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin n → V, (∀ i, v i ∈ S) ∧ LinearIndependent ℝ v ∧
      (∀ i l, |B (v i) (v l) - B (u i) (u l)| < ε) ∧
      (∀ i l, |⟪J (v i), J (v l)⟫_ℝ - ⟪J (u i), J (u l)⟫_ℝ| < ε) := by sorry
