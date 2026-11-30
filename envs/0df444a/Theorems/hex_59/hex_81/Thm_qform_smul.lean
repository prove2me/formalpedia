-- Prove2me | Theorems.hex_59.hex_81.Thm_qform_smul
-- name    : qform_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:35:51.380253+00:00
-- url     : https://prove2.me/theorems/5981db44-6455-4f06-87e7-bcc42e4e2065
-- title:
--   qform smul: qform smul
-- statement:
--   The qform smul construction uses the qform smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2013-L2022
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2013-L2022

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem qform_smul {m : ℕ} (A : Fin m → Fin m → ℂ) (c : Fin m → ℂ) (t : ℝ) :
    qform A ((t : ℂ) • c) = t ^ 2 * qform A c := by sorry
