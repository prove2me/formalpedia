-- Prove2me | Theorems.hex_c0.hex_64.Thm_Nock_Verb_finite_of_valid_or_invalid
-- name    : Nock.Verb.finite_of_valid_or_invalid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:10:48.534805+00:00
-- url     : https://prove2.me/theorems/c064dc29-3748-4503-9ebb-282407f3fe62
-- title:
--   Verb: finite of valid or invalid
-- statement:
--   **`Corr`** (`main.tex:1137–1138`).
--       All valid and invalid verbs are finite.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PureNock/Trace.lean#L304-L305
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PureNock/Trace.lean#L304-L305

module
public import Definitions.hex_69.hex_bb.Def_LeanPool_PureNock_Verb
public import Batteries.Tactic.Alias
public import Definitions.hex_df.hex_71.Def_LeanPool_PureNock_Trace
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb

theorem Nock.Verb.finite_of_valid_or_invalid {F : Verb} (h : Valid F ∨ Invalid F) : Finite F := by sorry
