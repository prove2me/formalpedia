-- Prove2me | Theorems.hex_6d.hex_96.Thm_TuranStability_CliqueRemoval_card_bound
-- name    : TuranStability.CliqueRemoval.card_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:04:56.781555+00:00
-- url     : https://prove2.me/theorems/6d96dce5-d74a-54b0-8a25-60ac34d55bd4
-- title:
--   Clique Removal: card bound
-- statement:
--   Parts of an equipartition with at most `B` parts have size at least `card α / (2 B)`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L45-L54
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L45-L54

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

theorem TuranStability.CliqueRemoval.card_bound {B : ℕ} {s : Finset α} (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ B)
    (hX : s ∈ P.parts) : card α / (2 * B : ℝ) ≤ #s := by sorry

alias «CliqueRemoval».«card_bound» := TuranStability.CliqueRemoval.card_bound
