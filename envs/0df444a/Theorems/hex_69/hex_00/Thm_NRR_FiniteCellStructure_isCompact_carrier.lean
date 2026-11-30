-- Prove2me | Theorems.hex_69.hex_00.Thm_NRR_FiniteCellStructure_isCompact_carrier
-- name    : NRR.FiniteCellStructure.isCompact_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:31.539371+00:00
-- url     : https://prove2.me/theorems/69001e39-86f2-523d-87c9-880b5b0c018e
-- title:
--   Finite Cell Structure: is Compact carrier
-- statement:
--   The Finite Cell Structure construction uses the is Compact carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FiniteCells.lean#L95-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FiniteCells.lean#L95-L97

import Mathlib
import Definitions.hex_ae.hex_3e.Def_NRR_PrimeModel
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.FiniteCellStructure
variable {X : Type*} [TopologicalSpace X]

theorem NRR.FiniteCellStructure.isCompact_carrier (P : FiniteCellStructure X) (c : P.Cell) :
    IsCompact (P.carrier c) := by sorry
