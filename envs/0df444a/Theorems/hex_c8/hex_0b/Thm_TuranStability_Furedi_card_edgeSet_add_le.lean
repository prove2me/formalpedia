-- Prove2me | Theorems.hex_c8.hex_0b.Thm_TuranStability_Furedi_card_edgeSet_add_le
-- name    : TuranStability.Furedi.card_edgeSet_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:38.667497+00:00
-- url     : https://prove2.me/theorems/c80b537c-038e-5297-8754-fc592365c985
-- title:
--   Furedi: card edge Set add le
-- statement:
--   **Füredi's partition inequality.** Every `K_{p+1}`-free finite graph has a partition into
--   `p` parts (the fibres of `f`) such that the number of edges of `G` plus the number of edges of
--   `G` inside the parts is at most the number of edges of the complete `p`-partite graph on these
--   parts.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L173-L199
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L173-L199

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem TuranStability.Furedi.card_edgeSet_add_le {W : Type*} [Finite W] (G : SimpleGraph W) {p : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) :
    ∃ f : W → Fin p, G.edgeSet.ncard + (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤
      ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard := by sorry

alias «Furedi».«card_edgeSet_add_le» := TuranStability.Furedi.card_edgeSet_add_le
