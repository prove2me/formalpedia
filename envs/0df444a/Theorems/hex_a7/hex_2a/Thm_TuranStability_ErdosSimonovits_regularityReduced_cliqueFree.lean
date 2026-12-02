-- Prove2me | Theorems.hex_a7.hex_2a.Thm_TuranStability_ErdosSimonovits_regularityReduced_cliqueFree
-- name    : TuranStability.ErdosSimonovits.regularityReduced_cliqueFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:05:59.922732+00:00
-- url     : https://prove2.me/theorems/a72a9dd8-34cd-5ae8-897c-4045d2d9250e
-- title:
--   Erdos Simonovits: regularity Reduced clique Free
-- statement:
--   The reduced graph of an `L`-free graph is `K_r`-free, provided `L` is properly
--   `r`-coloured and the parameters allow the embedding lemma.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/StabilityGeneral.lean#L40-L70
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/StabilityGeneral.lean#L40-L70

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
public import Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits

theorem TuranStability.ErdosSimonovits.regularityReduced_cliqueFree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {β : Type*} [Fintype β] (L : SimpleGraph β)
    {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    {P : Finpartition (univ : Finset α)} {B : ℕ} {η d ε : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hd₁ : d ≤ 1) (hηd : 2 * card β * η ≤ d ^ card β) (hdη : d + η ≤ ε / 4)
    (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ B)
    (hsize : 2 * card β ≤ d ^ card β * (card α / (2 * B : ℝ))) (hL : ¬ L.IsContained G) :
    (G.regularityReduced P η (ε / 4)).CliqueFree r := by sorry

alias «ErdosSimonovits».«regularityReduced_cliqueFree» := TuranStability.ErdosSimonovits.regularityReduced_cliqueFree
