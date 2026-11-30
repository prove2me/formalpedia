-- Prove2me | Theorems.hex_55.hex_02.Thm_qform_sub_le
-- name    : qform_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:34:53.906766+00:00
-- url     : https://prove2.me/theorems/5502ce52-52c0-5037-8db8-a4f7538ec836
-- title:
--   qform sub le: qform sub le
-- statement:
--   The qform sub le construction uses the qform sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2024-L2046
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2024-L2046

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem qform_sub_le {m : ℕ} (A B : Fin m → Fin m → ℂ) (c : Fin m → ℂ) (hc : ‖c‖ ≤ 1) {η : ℝ}
    (hη : ∀ i j, ‖B i j - A i j‖ ≤ η) : |qform B c - qform A c| ≤ m ^ 2 * η := by sorry
