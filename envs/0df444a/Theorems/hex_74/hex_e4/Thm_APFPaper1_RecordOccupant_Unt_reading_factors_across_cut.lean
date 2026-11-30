-- Prove2me | Theorems.hex_74.hex_e4.Thm_APFPaper1_RecordOccupant_Unt_reading_factors_across_cut
-- name    : APFPaper1.RecordOccupant.Unt.reading_factors_across_cut
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T14:31:08.446205+00:00
-- url     : https://prove2.me/theorems/74e4c130-8841-428b-8c0e-dd5ba0781c08
-- title:
--   reading factors across cut
-- statement:
--   Result: reading factors across cut. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem reading_factors_across_cut (reads : D → X → Bool) (A : Set D) (p : Unt D) :
--       ∃ fA fB : X → Bool,
--         (∀ x y, (∀ d ∈ A, reads d x = reads d y) → fA x = fA y) ∧
--         (∀ x y, (∀ d, d ∉ A → reads d x = reads d y) → fB x = fB y) ∧
--         ∀ x, reading reads p x = (fA x != fB x)
--   ```
--
--   Module context and limits: IsRelation exposes three ordinary Boolean conditions: common-complement invariance, settling neither argument, and excluding at least one pair. They imply same/opposite sides and are proved for those examples. Unt builds XOR units recursively; ByLevels is an explicit, uninstalled predicate. Its parity witness and reading factorization do not establish physical K4.
--
--   Source scope parameters:
--
--   ```lean
--   universe u
--   variable {D : Type u} {X : Type*}
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper1_RecordOccupant_units_and_levels:123; pullbacks v39; source SHA-256 99fc6f50960d16a10761a351e4333cc422a25416f40f0b28c85d41319deb04c1']

import Definitions.hex_11.hex_15.Def_APFPaper1_RecordOccupant_units_and_levels_Vocabulary
import Definitions.hex_cb.hex_cb.Def_APFPaper1_RecordOccupant_three_way_relation_Vocabulary
import Theorems.hex_ef.hex_8e.Thm_APFPaper1_RecordOccupant_Parity_every_combination_held
import Theorems.hex_6b.hex_e4.Thm_APFPaper1_RecordOccupant_Parity_members_raw
import Theorems.hex_64.hex_54.Thm_APFPaper1_RecordOccupant_Parity_pairs_unsettled
import Theorems.hex_23.hex_ad.Thm_APFPaper1_RecordOccupant_Parity_triple_settled
import Theorems.hex_87.hex_da.Thm_APFPaper1_RecordOccupant_Parity_turnover_keeps_pair_relations
import Theorems.hex_24.hex_03.Thm_APFPaper1_RecordOccupant_Parity_turnover_breaks_record
import Theorems.hex_75.hex_06.Thm_APFPaper1_RecordOccupant_Parity_is_pair_relation_one_level_up

set_option autoImplicit false

universe u

namespace APFPaper1.RecordOccupant
end APFPaper1.RecordOccupant
open APFPaper1
open APFPaper1.RecordOccupant
namespace Unt
end Unt
open Unt
variable {D : Type u} {X : Type*}

theorem APFPaper1.RecordOccupant.Unt.reading_factors_across_cut (reads : D → X → Bool) (A : Set D) (p : Unt D) :
    ∃ fA fB : X → Bool,
      (∀ x y, (∀ d ∈ A, reads d x = reads d y) → fA x = fA y) ∧
      (∀ x y, (∀ d, d ∉ A → reads d x = reads d y) → fB x = fB y) ∧
      ∀ x, reading reads p x = (fA x != fB x) := by sorry
