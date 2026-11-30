-- Prove2me | Theorems.hex_d0.hex_f4.Thm_NRR_BarredPermutation_isFace_relabel
-- name    : NRR.BarredPermutation.isFace_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:56.142333+00:00
-- url     : https://prove2.me/theorems/d0f4bb94-965f-5bc2-881a-a0cb842cbdfc
-- title:
--   Barred Permutation: is Face relabel
-- statement:
--   The Barred Permutation construction uses the is Face relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L172-L180
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L172-L180

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isFace_relabel
    {a b : BarredPermutation p}
    (h : a.IsFace b) (σ : Equiv.Perm (Fin p)) :
    (a.relabel σ).IsFace (b.relabel σ) := by sorry
