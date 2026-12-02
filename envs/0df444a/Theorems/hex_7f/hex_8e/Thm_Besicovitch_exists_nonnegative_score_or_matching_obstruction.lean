-- Prove2me | Theorems.hex_7f.hex_8e.Thm_Besicovitch_exists_nonnegative_score_or_matching_obstruction
-- name    : Besicovitch.exists_nonnegative_score_or_matching_obstruction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:58:41.12105+00:00
-- url     : https://prove2.me/theorems/7f8eb5d8-de72-548b-b42a-3d32b9131e5f
-- title:
--   Besicovitch: exists nonnegative score or matching obstruction
-- statement:
--   Every admissible endpoint configuration has a nonnegative packing or an obstructing child
--   matching.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FailureTree.lean#L140-L174
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FailureTree.lean#L140-L174

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
public import Definitions.hex_f8.hex_4f.Def_Besicovitch_SixPoint_RowColumnRescue
public import Definitions.hex_a1.hex_d3.Def_Besicovitch_SixPoint_FailureTree
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]

theorem Besicovitch.exists_nonnegative_score_or_matching_obstruction [InnerProductSpace ℝ E]
    (configuration : SixPointConfiguration E) (h : configuration.IsAdmissibleAt barS) :
    (∃ packing : SixPointPacking configuration, 0 ≤ packing.score barS) ∨
      (2 * barC - 1) *
          (dist (configuration .red .left) (configuration .red .right) +
            dist (configuration .blue .left) (configuration .blue .right)) ≤
        dist (configuration .red .left) (configuration .blue .left) +
          dist (configuration .red .right) (configuration .blue .right) ∨
      (2 * barC - 1) *
          (dist (configuration .red .left) (configuration .red .right) +
            dist (configuration .blue .left) (configuration .blue .right)) ≤
        dist (configuration .red .left) (configuration .blue .right) +
          dist (configuration .red .right) (configuration .blue .left) := by sorry
