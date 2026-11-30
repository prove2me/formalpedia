-- Prove2me | Theorems.hex_63.hex_b9.Thm_DirichletBridge_dirichletResolventZero_strictPositive
-- name    : DirichletBridge.dirichletResolventZero_strictPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:04.861238+00:00
-- url     : https://prove2.me/theorems/63b9fc7c-ac0f-4d97-84a4-51df24482cc6
-- title:
--   Dirichlet Bridge: dirichlet Resolvent Zero strict Positive
-- statement:
--   The Dirichlet Bridge construction uses the dirichlet Resolvent Zero strict Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5652-L5656
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5652-L5656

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

theorem DirichletBridge.dirichletResolventZero_strictPositive (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (f : DomainL2 Ω) (hf : f ≠ 0) :
    0 < ⟪dirichletResolventZero Ω hbdd f, f⟫_ℝ := by sorry
