-- Prove2me | Theorems.hex_73.hex_92.Thm_DirichletBridge_inclusion_compact_of_subset_ball
-- name    : DirichletBridge.inclusion_compact_of_subset_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:36.083484+00:00
-- url     : https://prove2.me/theorems/7392ed0c-4d8c-5d64-b567-dba90cdd6eb6
-- title:
--   Dirichlet Bridge: inclusion compact of subset ball
-- statement:
--   The Dirichlet Bridge construction uses the inclusion compact of subset ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6424-L6432
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6424-L6432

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace

theorem DirichletBridge.inclusion_compact_of_subset_ball (Ω : Set ℂ) (hOpen : IsOpen Ω)
    (R : ℝ) (hR : 0 < R) (hΩ : Ω ⊆ ball (0 : ℂ) R) :
    IsCompactOperator (inclusion Ω) := by sorry
