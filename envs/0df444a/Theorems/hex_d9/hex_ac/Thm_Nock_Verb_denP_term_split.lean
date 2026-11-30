-- Prove2me | Theorems.hex_d9.hex_ac.Thm_Nock_Verb_denP_term_split
-- name    : Nock.Verb.denP_term_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:14:41.319037+00:00
-- url     : https://prove2.me/theorems/d9ac36db-5fdb-4f8e-a023-95b0c3b44fe5
-- title:
--   Verb: den P term split
-- statement:
--   The Verb construction uses the den P term split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PureNock/PureComplete.lean#L87-L100
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PureNock/PureComplete.lean#L87-L100

module
public import Definitions.hex_74.hex_36.Def_LeanPool_PureNock_PureAgreement
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_ef.hex_f7.Def_LeanPool_PureNock_PureComplete
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun

theorem Nock.Verb.denP_term_split {l r : Verb} {f : Nat} {x : Noun}
    (htl : isTerminal l = true) (htr : isTerminal r = true)
    (h : denP (f + 1) (Verb.node .null l r) = some x) :
    denP f l = some l.noun ∧ denP f r = some r.noun := by sorry
