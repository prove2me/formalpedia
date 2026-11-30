-- Prove2me | Theorems.hex_68.hex_f9.Thm_DirichletBridge_disk_quartic_bound_core
-- name    : DirichletBridge.disk_quartic_bound_core
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:27.02836+00:00
-- url     : https://prove2.me/theorems/68f92002-7bff-5aec-834e-760c64608f80
-- title:
--   Dirichlet Bridge: disk quartic bound core
-- statement:
--   The Dirichlet Bridge construction uses the disk quartic bound core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5925-L5934
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5925-L5934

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.disk_quartic_bound_core (u : SmoothCore unitDisk) :
    ‖inclusion unitDisk (coreToH01 unitDisk u)‖ ^ 4 ≤
      (‖diskGreen (inclusion unitDisk (coreToH01 unitDisk u))‖ *
        ‖inclusion unitDisk (coreToH01 unitDisk u)‖) *
      energy unitDisk (coreToH01 unitDisk u) := by sorry
