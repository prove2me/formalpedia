-- Prove2me | Theorems.hex_8a.hex_fb.Thm_DirichletBridge_complexDirichletResolventZero_compact
-- name    : DirichletBridge.complexDirichletResolventZero_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:40:02.158615+00:00
-- url     : https://prove2.me/theorems/8afba2fa-ed4e-5dd2-aabd-a0d60bbb075c
-- title:
--   Dirichlet Bridge: complex Dirichlet Resolvent Zero compact
-- statement:
--   The Dirichlet Bridge construction uses the complex Dirichlet Resolvent Zero compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7200-L7204
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7200-L7204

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

theorem DirichletBridge.complexDirichletResolventZero_compact (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) :
    IsCompactOperator (complexDirichletResolventZero Ω hbdd) := by sorry
