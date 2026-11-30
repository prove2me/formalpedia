-- Prove2me | Theorems.hex_d7.hex_2e.Thm_P2M_fderiv_herglotzWave_apply__25bdd0304b57
-- name    : P2M_fderiv_herglotzWave_apply__25bdd0304b57
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:40.604623+00:00
-- url     : https://prove2.me/theorems/d72eebec-c1c9-5dcc-8d8a-490c87982fb1
-- title:
--   P2 M fderiv herglotz Wave apply  25bdd0304b57: P2 M fderiv herglotz Wave apply  25bdd0304b57
-- statement:
--   The P2 M fderiv herglotz Wave apply  25bdd0304b57 construction uses the P2 M fderiv herglotz Wave apply  25bdd0304b57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1337-L1340
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1337-L1340

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem P2M_fderiv_herglotzWave_apply__25bdd0304b57 (k : ℝ) (a : CircFun) (y w : ℂ) :
    fderiv ℝ (herglotzWave k a) y w = circCoeff 0 (herglotzDir k a y * herglotzPhase k w) := by sorry

alias «fderiv_herglotzWave_apply'» := P2M_fderiv_herglotzWave_apply__25bdd0304b57
