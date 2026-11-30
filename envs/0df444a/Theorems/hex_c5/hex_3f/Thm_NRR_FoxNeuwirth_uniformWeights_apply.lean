-- Prove2me | Theorems.hex_c5.hex_3f.Thm_NRR_FoxNeuwirth_uniformWeights_apply
-- name    : NRR.FoxNeuwirth.uniformWeights_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:20:40.100601+00:00
-- url     : https://prove2.me/theorems/c53f26ef-efca-5745-8dd8-18b76c209808
-- title:
--   Fox Neuwirth: uniform Weights apply
-- statement:
--   The Fox Neuwirth construction uses the uniform Weights apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L37-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceZero.lean#L37-L40

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.uniformWeights_apply
    (hp : Nat.Prime p) (i : Fin p) :
    uniformWeights hp i = 1 / (p : Real) := by sorry

attribute [defeq] NRR.FoxNeuwirth.uniformWeights_apply
