-- Prove2me | Theorems.hex_af.hex_2d.Thm_NRR_FiniteCellStructure_relInterior_subset_carrier
-- name    : NRR.FiniteCellStructure.relInterior_subset_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:31.170133+00:00
-- url     : https://prove2.me/theorems/af2dfaf1-deef-5fd2-aa03-6395e41c7c87
-- title:
--   Finite Cell Structure: rel Interior subset carrier
-- statement:
--   The Finite Cell Structure construction uses the rel Interior subset carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FiniteCells.lean#L90-L93
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FiniteCells.lean#L90-L93

import Mathlib
import Definitions.hex_ae.hex_3e.Def_NRR_PrimeModel
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.FiniteCellStructure
variable {X : Type*} [TopologicalSpace X]

theorem NRR.FiniteCellStructure.relInterior_subset_carrier (P : FiniteCellStructure X) (c : P.Cell) :
    P.relInterior c ⊆ P.carrier c := by sorry
