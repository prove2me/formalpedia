-- Prove2me | Theorems.hex_bc.hex_67.Thm_SumsDifferences_GridClosedForm_Z_rec
-- name    : SumsDifferences.GridClosedForm.Z_rec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:30:46.879709+00:00
-- url     : https://prove2.me/theorems/bc67ec3d-cb3e-4c73-85ad-d3f86d8dfcdc
-- title:
--   Grid Closed Form: Z rec
-- statement:
--   The Grid Closed Form construction uses the Z rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L105-L113
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L105-L113

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm

theorem SumsDifferences.GridClosedForm.Z_rec (k : ℕ) : Z (k + 2) = (k + 4) * Z (k + 1) - (k + 1) * Z k := by sorry
