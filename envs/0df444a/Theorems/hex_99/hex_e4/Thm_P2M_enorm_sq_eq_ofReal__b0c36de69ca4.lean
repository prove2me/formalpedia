-- Prove2me | Theorems.hex_99.hex_e4.Thm_P2M_enorm_sq_eq_ofReal__b0c36de69ca4
-- name    : P2M_enorm_sq_eq_ofReal__b0c36de69ca4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:54.416619+00:00
-- url     : https://prove2.me/theorems/99e438df-bd19-5ab8-a526-7b1d75e42f2e
-- title:
--   P2 M enorm sq eq of Real  b0c36de69ca4: P2 M enorm sq eq of Real  b0c36de69ca4
-- statement:
--   The P2 M enorm sq eq of Real  b0c36de69ca4 construction uses the P2 M enorm sq eq of Real  b0c36de69ca4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8925-L8927
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8925-L8927

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem P2M_enorm_sq_eq_ofReal__b0c36de69ca4 {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by sorry

alias «enorm_sq_eq_ofReal'» := P2M_enorm_sq_eq_ofReal__b0c36de69ca4
