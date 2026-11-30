-- Prove2me | Theorems.hex_8d.hex_84.Thm_herglotzPhase_rot
-- name    : herglotzPhase_rot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:40.651351+00:00
-- url     : https://prove2.me/theorems/8d8486e0-de4f-5ede-967b-b069ef08ff3d
-- title:
--   herglotz Phase rot: herglotz Phase rot
-- statement:
--   The herglotz Phase rot construction uses the herglotz Phase rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1909-L1916
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1909-L1916

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotzPhase_rot (k : ℝ) (z : ℂ) (θ : ℝ) (x : AddCircle (2 * π)) :
    herglotzPhase k (cexp (θ * I) * z) x = herglotzPhase k z (x - θ) := by sorry
