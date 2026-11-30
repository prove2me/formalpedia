-- Prove2me | Theorems.hex_7f.hex_2c.Thm_DirichletBridge_complexDomainJet_ext
-- name    : DirichletBridge.complexDomainJet_ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:58.652129+00:00
-- url     : https://prove2.me/theorems/7f2c1724-0cad-5565-87b0-362d1c1252eb
-- title:
--   Dirichlet Bridge: complex Domain Jet ext
-- statement:
--   The Dirichlet Bridge construction uses the complex Domain Jet ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7349-L7356
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7349-L7356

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.complexDomainJet_ext (Ω : Set ℂ) {x y : ComplexDomainJet Ω}
    (hr : realJetPart Ω x = realJetPart Ω y)
    (hi : imagJetPart Ω x = imagJetPart Ω y) : x = y := by sorry
