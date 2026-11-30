-- Prove2me | Theorems.hex_7b.hex_86.Thm_DirichletBridge_inclusion_unitDisk_compact
-- name    : DirichletBridge.inclusion_unitDisk_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:47.873017+00:00
-- url     : https://prove2.me/theorems/7b863a42-c287-5a69-898b-6704055c3adc
-- title:
--   Dirichlet Bridge: inclusion unit Disk compact
-- statement:
--   The Dirichlet Bridge construction uses the inclusion unit Disk compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5952-L5962
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5952-L5962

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

theorem DirichletBridge.inclusion_unitDisk_compact : IsCompactOperator (inclusion unitDisk) := by sorry
