-- Prove2me | Theorems.hex_5d.hex_bd.Thm_DirichletBridge_complexDirichletResolventZero_injective
-- name    : DirichletBridge.complexDirichletResolventZero_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:01:56.06459+00:00
-- url     : https://prove2.me/theorems/5dbd5179-2fee-5c67-9172-83ee11d4609e
-- title:
--   Dirichlet Bridge: complex Dirichlet Resolvent Zero injective
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Resolvent Zero injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7206-L7210
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7206-L7210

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
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexDirichletResolventZero_injective (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    Function.Injective (complexDirichletResolventZero Ω hbdd) := by sorry
