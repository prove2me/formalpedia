-- Prove2me | Theorems.hex_d4.hex_d8.Thm_DirichletBridge_polya_extended_iff_real
-- name    : DirichletBridge.polya_extended_iff_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:26:46.136026+00:00
-- url     : https://prove2.me/theorems/d4d8b4cc-1723-5a72-aea2-593411b204b6
-- title:
--   Dirichlet Bridge: polya extended iff real
-- statement:
--   The Dirichlet Bridge construction uses the polya extended iff real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3869-L3880
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3869-L3880

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real

theorem DirichletBridge.polya_extended_iff_real (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (j : ℕ) :
    (ENNReal.ofReal (4 * π * j) < volume Ω * dirichletEigenvalue Ω j) ↔
      (4 * π * j < (volume Ω).toReal * variationalEigenvalue Ω j) := by sorry
