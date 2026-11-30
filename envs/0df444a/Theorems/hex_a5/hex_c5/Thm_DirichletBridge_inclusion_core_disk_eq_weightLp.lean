-- Prove2me | Theorems.hex_a5.hex_c5.Thm_DirichletBridge_inclusion_core_disk_eq_weightLp
-- name    : DirichletBridge.inclusion_core_disk_eq_weightLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:26.824227+00:00
-- url     : https://prove2.me/theorems/a5c510e9-2b9c-5bc7-bbcf-3fc0c310ae64
-- title:
--   Dirichlet Bridge: inclusion core disk eq weight Lp
-- statement:
--   The Dirichlet Bridge construction uses the inclusion core disk eq weight Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5905-L5913
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5905-L5913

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

theorem DirichletBridge.inclusion_core_disk_eq_weightLp (u : SmoothCore unitDisk) :
    inclusion unitDisk (coreToH01 unitDisk u) = weightLp unitDiskWeight u.property := by sorry
