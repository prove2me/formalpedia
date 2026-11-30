-- Prove2me | Theorems.hex_75.hex_46.Thm_DirichletBridge_dirichletOperator_eigenvector_iff_weak
-- name    : DirichletBridge.dirichletOperator_eigenvector_iff_weak
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:32:56.127362+00:00
-- url     : https://prove2.me/theorems/754670c4-46e6-58b9-8763-3570dc3c4831
-- title:
--   Dirichlet Bridge: dirichlet Operator eigenvector iff weak
-- statement:
--   The Dirichlet Bridge construction uses the dirichlet Operator eigenvector iff weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5687-L5694
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5687-L5694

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
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace

theorem DirichletBridge.dirichletOperator_eigenvector_iff_weak (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u : H01 Ω) (lam : ℝ) :
    (∃ hu : inclusion Ω u ∈ (dirichletOperator Ω hbdd).domain,
      dirichletOperator Ω hbdd ⟨inclusion Ω u, hu⟩ = lam • inclusion Ω u) ↔
      ∀ v : H01 Ω, energyForm Ω u v = lam * ⟪inclusion Ω u, inclusion Ω v⟫_ℝ := by sorry
