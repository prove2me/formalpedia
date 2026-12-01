-- Prove2me | Theorems.hex_8f.hex_05.Thm_ErdosSimonovits_regularityReduced_cliqueFree
-- name    : ErdosSimonovits.regularityReduced_cliqueFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:51.706328+00:00
-- url     : https://prove2.me/theorems/8f05feda-8a79-50ab-8054-b5b2fdde078f
-- title:
--   Erdos Simonovits: regularity Reduced clique Free
-- statement:
--   The reduced graph of an `L`-free graph is `K_r`-free, provided `L` is properly
--   `r`-coloured and the parameters allow the embedding lemma.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/StabilityGeneral.lean#L40-L70
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/StabilityGeneral.lean#L40-L70

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
public import Definitions.hex_f9.hex_d4.Def_StabilityLib_StabilityGeneral
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits

theorem ErdosSimonovits.regularityReduced_cliqueFree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {β : Type*} [Fintype β] (L : SimpleGraph β)
    {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    {P : Finpartition (univ : Finset α)} {B : ℕ} {η d ε : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hd₁ : d ≤ 1) (hηd : 2 * card β * η ≤ d ^ card β) (hdη : d + η ≤ ε / 4)
    (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ B)
    (hsize : 2 * card β ≤ d ^ card β * (card α / (2 * B : ℝ))) (hL : ¬ L.IsContained G) :
    (G.regularityReduced P η (ε / 4)).CliqueFree r := by sorry
