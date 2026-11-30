-- Prove2me | Theorems.hex_5e.hex_44.Thm_CliqueRemoval_aux_lt_two_mul
-- name    : CliqueRemoval.aux_lt_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:13.842798+00:00
-- url     : https://prove2.me/theorems/5e445c70-4e57-58f8-a0b0-bd0ea45fd280
-- title:
--   Clique Removal: aux lt two mul
-- statement:
--   Arithmetic helper: `n < 2 k (n / k)` when `0 < k ≤ n`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L38-L42
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueRemoval.lean#L38-L42

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem CliqueRemoval.aux_lt_two_mul {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : n < 2 * k * (n / k) := by sorry
