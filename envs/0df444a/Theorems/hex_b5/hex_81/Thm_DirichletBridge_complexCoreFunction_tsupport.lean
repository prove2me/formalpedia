-- Prove2me | Theorems.hex_b5.hex_81.Thm_DirichletBridge_complexCoreFunction_tsupport
-- name    : DirichletBridge.complexCoreFunction_tsupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:42:18.282747+00:00
-- url     : https://prove2.me/theorems/b581a977-a627-550b-a817-8a708a4070f4
-- title:
--   Dirichlet Bridge: complex Core Function tsupport
-- statement:
--   The Dirichlet Bridge construction uses the complex Core Function tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7778-L7786
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7778-L7786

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
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexCoreFunction_tsupport (Ω : Set ℂ) (p : ComplexSmoothCorePair Ω) :
    tsupport (complexCoreFunction Ω p) ⊆ Ω := by sorry
