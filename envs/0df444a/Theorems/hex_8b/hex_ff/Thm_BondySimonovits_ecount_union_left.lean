-- Prove2me | Theorems.hex_8b.hex_ff.Thm_BondySimonovits_ecount_union_left
-- name    : BondySimonovits.ecount_union_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T05:07:13.090547+00:00
-- url     : https://prove2.me/theorems/8bff13da-3c4f-4396-bb9d-cae5bd5f6a54
-- title:
--   Bondy Simonovits: ecount union left
-- statement:
--   The Bondy Simonovits construction uses the ecount union left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/bondy-simonovits/blob/a4ca4b28a0d82735316fd73a5a11303231109fc7/BondySimonovitsLib/BSGrowth.lean#L36-L39
-- source:
--   https://github.com/jtraverso/bondy-simonovits/blob/a4ca4b28a0d82735316fd73a5a11303231109fc7/BondySimonovitsLib/BSGrowth.lean#L36-L39

module
public import Definitions.hex_84.hex_4c.Def_BondySimonovitsLib_BSCycle
public import Definitions.hex_96.hex_2c.Def_BondySimonovitsLib_BSGrowth
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open BondySimonovits
variable {V : Type*} [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]

theorem BondySimonovits.ecount_union_left (A A' B : Finset V) (h : Disjoint A A') :
    ecount K (A ∪ A') B = ecount K A B + ecount K A' B := by sorry
