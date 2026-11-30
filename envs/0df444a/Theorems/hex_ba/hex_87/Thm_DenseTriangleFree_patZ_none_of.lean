-- Prove2me | Theorems.hex_ba.hex_87.Thm_DenseTriangleFree_patZ_none_of
-- name    : DenseTriangleFree.patZ_none_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T22:51:52.232647+00:00
-- url     : https://prove2.me/theorems/ba87da78-42f0-4a57-824d-da34221fed2a
-- title:
--   Dense Triangle Free: pat Z none of
-- statement:
--   The Dense Triangle Free construction uses the pat Z none of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/jin-triangle-free/blob/ae47df0ddb29c58a71afed658f9bf74aef1b6e90/JinLib/Patterns.lean#L600-L611
-- source:
--   https://github.com/jtraverso/jin-triangle-free/blob/ae47df0ddb29c58a71afed658f9bf74aef1b6e90/JinLib/Patterns.lean#L600-L611

module
public import Mathlib
public import Definitions.hex_e7.hex_98.Def_JinLib_Pairs
public import Definitions.hex_d4.hex_8a.Def_JinLib_Maximal
public import Definitions.hex_b8.hex_96.Def_JinLib_Patterns
set_option autoImplicit true
@[expose] public section
public section
open DenseTriangleFree
open SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h3 : G.CliqueFree 3) (hmax : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
  (hδ : 10 * Fintype.card V < 29 * G.minDegree)
include h3 hmax hδ

theorem DenseTriangleFree.patZ_none_of
    (hbest : ∀ (b : V) (W : Fin 5 → V), IsPair G b W → (sSet G b W).card ≤ 0)
    (a : V) (U : Fin 5 → V) (hp : IsPair G a U)
    (hS : sSet G a U = (∅ : Finset (Fin 5))) :
    False := by sorry
