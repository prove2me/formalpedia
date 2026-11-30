-- Prove2me | Theorems.hex_72.hex_4e.Thm_Nock_Verb_EvN_op10
-- name    : Nock.Verb.EvN_op10
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:07:07.543999+00:00
-- url     : https://prove2.me/theorems/724ed47e-cdb1-41f5-8dd7-38b813bab877
-- title:
--   Verb: Ev N op10
-- statement:
--   The Verb construction uses the Ev N op10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PureNock/Agreement.lean#L445-L465
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PureNock/Agreement.lean#L445-L465

module
public import Definitions.hex_69.hex_bb.Def_LeanPool_PureNock_Verb
public import Definitions.hex_23.hex_be.Def_LeanPool_PureNock_Semantics
public import Definitions.hex_fe.hex_1a.Def_LeanPool_PureNock_Agreement
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun

theorem Nock.Verb.EvN_op10 {subj tail x} : Ev subj (.cell (.atom 10) tail) x ↔
    ∃ ax c d new old, tail = .cell (.cell (.atom ax) c) d ∧
      Ev subj c new ∧ Ev subj d old ∧ Noun.edit ax new old = some x := by sorry
