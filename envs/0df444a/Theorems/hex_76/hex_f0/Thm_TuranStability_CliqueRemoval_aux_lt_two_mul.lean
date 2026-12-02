-- Prove2me | Theorems.hex_76.hex_f0.Thm_TuranStability_CliqueRemoval_aux_lt_two_mul
-- name    : TuranStability.CliqueRemoval.aux_lt_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:04:56.899962+00:00
-- url     : https://prove2.me/theorems/76f0e776-f64f-51fb-a207-804783b548a8
-- title:
--   Clique Removal: aux lt two mul
-- statement:
--   Arithmetic helper: `n < 2 k (n / k)` when `0 < k ≤ n`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L38-L42
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L38-L42

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem TuranStability.CliqueRemoval.aux_lt_two_mul {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : n < 2 * k * (n / k) := by sorry

alias «CliqueRemoval».«aux_lt_two_mul» := TuranStability.CliqueRemoval.aux_lt_two_mul
