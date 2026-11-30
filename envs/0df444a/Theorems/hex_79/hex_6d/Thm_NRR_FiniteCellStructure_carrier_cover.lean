-- Prove2me | Theorems.hex_79.hex_6d.Thm_NRR_FiniteCellStructure_carrier_cover
-- name    : NRR.FiniteCellStructure.carrier_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:22.179739+00:00
-- url     : https://prove2.me/theorems/796d20eb-b3f1-59ce-8d13-d1e142413b3b
-- title:
--   Finite Cell Structure: carrier cover
-- statement:
--   The Finite Cell Structure construction uses the carrier cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FiniteCells.lean#L99-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FiniteCells.lean#L99-L107

import Mathlib
import Definitions.hex_ae.hex_3e.Def_NRR_PrimeModel
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.FiniteCellStructure
variable {X : Type*} [TopologicalSpace X]

theorem NRR.FiniteCellStructure.carrier_cover (P : FiniteCellStructure X) :
    ⋃ c : P.Cell, P.carrier c = Set.univ := by sorry
