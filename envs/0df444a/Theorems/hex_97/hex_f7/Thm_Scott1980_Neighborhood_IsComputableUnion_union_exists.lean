-- Prove2me | Theorems.hex_97.hex_f7.Thm_Scott1980_Neighborhood_IsComputableUnion_union_exists
-- name    : Scott1980.Neighborhood.IsComputableUnion.union_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:17:59.612718+00:00
-- url     : https://prove2.me/theorems/97f717a2-d2bd-4d51-8199-83e3255be92f
-- title:
--   Is Computable Union: union exists
-- statement:
--   **Under `UnionClosed`, the existential is unconditionally true** — every `X n ∪ X m` is a
--   genuine neighbourhood, hence indexed by `P.surj`. Mirrors
--   `IsComputableDiff.diff_exists_iff_ne_empty`, but simpler: `∪` has no "-or-empty" branch to rule
--   out, so this is a plain existence fact rather than an `iff`. Not needed to *state*
--   `IsComputableUnion` (kept off the structure itself, matching how `DiffClosed`/`UnionClosed` are
--   separate hypotheses from `ComputablePresentation` elsewhere in this file); recorded here for
--   convenience, though the eventual `(d)(4)(c)`/`(d)` instantiation is expected to discharge
--   `unionIdx_spec`'s hypothesis directly from `XPseq_mem`/`YPseq_mem`-style facts specific to the
--   atoms actually in play, rather than from a blanket `UnionClosed` on all of `D`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1970-L1972
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1970-L1972

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718
open Scott1980.Neighborhood.IsComputableUnion
variable {α : Type*} {V : NeighborhoodSystem α} {P : ComputablePresentation V}

theorem Scott1980.Neighborhood.IsComputableUnion.union_exists (hunion : V.UnionClosed) (n m : ℕ) :
    ∃ k, P.X k = P.X n ∪ P.X m := by sorry
