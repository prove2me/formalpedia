-- Prove2me | Theorems.hex_8e.hex_66.Thm_TuranStability_Furedi_key_ineq
-- name    : TuranStability.Furedi.key_ineq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:47.564191+00:00
-- url     : https://prove2.me/theorems/8e667317-a515-4e9c-8164-2bdf1e916822
-- title:
--   Furedi: key ineq
-- statement:
--   The Furedi construction uses the key ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L49-L158
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L49-L158

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
variable {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]

theorem TuranStability.Furedi.key_ineq (p : ℕ) : ∀ S : Finset W, (∀ t ⊆ S, ¬ G.IsNClique (p + 1) t) →
    ∃ f : W → ℕ, (∀ w ∈ S, f w < p) ∧ lhsCount G S f ≤ rhsCount S f := by sorry

alias «Furedi».«key_ineq» := TuranStability.Furedi.key_ineq
