-- Prove2me | Theorems.hex_4a.hex_da.Thm_DirichletBridge_complexH01_norm_sq
-- name    : DirichletBridge.complexH01_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:41:54.902397+00:00
-- url     : https://prove2.me/theorems/4adac4a5-a2c4-4a6e-b4e1-fc9f9a61725a
-- title:
--   Dirichlet Bridge: complex H01 norm sq
-- statement:
--   The inherited jet norm is exactly the usual H¹ form norm.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7650-L7656
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L7650-L7656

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

theorem DirichletBridge.complexH01_norm_sq (Ω : Set ℂ) (u : ComplexH01 Ω) :
    ‖u‖ ^ 2 = ‖complexInclusion Ω u‖ ^ 2 + (complexEnergyForm Ω u u).re := by sorry
