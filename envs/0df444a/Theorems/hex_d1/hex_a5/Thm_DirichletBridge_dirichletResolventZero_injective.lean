-- Prove2me | Theorems.hex_d1.hex_a5.Thm_DirichletBridge_dirichletResolventZero_injective
-- name    : DirichletBridge.dirichletResolventZero_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:06.214835+00:00
-- url     : https://prove2.me/theorems/d1a56767-6313-491c-8765-98a240f1859d
-- title:
--   Dirichlet Bridge: dirichlet Resolvent Zero injective
-- statement:
--   The Dirichlet Bridge construction uses the dirichlet Resolvent Zero injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5658-L5661
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5658-L5661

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

theorem DirichletBridge.dirichletResolventZero_injective (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : Function.Injective (dirichletResolventZero Ω hbdd) := by sorry
