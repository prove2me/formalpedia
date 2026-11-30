-- Prove2me | Theorems.hex_9c.hex_83.Thm_DirichletBridge_value_injective
-- name    : DirichletBridge.value_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:56:32.621375+00:00
-- url     : https://prove2.me/theorems/9c83350e-c809-5ae7-b064-b051a8532fd0
-- title:
--   Dirichlet Bridge: value injective
-- statement:
--   The Dirichlet Bridge construction uses the value injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4125-L4129
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4125-L4129

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.value_injective (Ω : Set ℂ) : Function.Injective (value Ω) := by sorry
