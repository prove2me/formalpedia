-- Prove2me | Theorems.hex_6e.hex_b7.Thm_Paper_Hypergraph_walk_stays_in_set
-- name    : Paper.Hypergraph.walk_stays_in_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:05:45.608164+00:00
-- url     : https://prove2.me/theorems/6eb73d91-0c02-4e05-9993-ce1e73829124
-- title:
--   Hypergraph: walk stays in set
-- statement:
--   The Hypergraph construction uses the walk stays in set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lnz/sparse-incidence-homomorphisms/blob/eaaead474600dd01474cf7d9504262daa49db386/Paper/RoundingRecursion.lean#L10-L17
-- source:
--   https://github.com/lnz/sparse-incidence-homomorphisms/blob/eaaead474600dd01474cf7d9504262daa49db386/Paper/RoundingRecursion.lean#L10-L17

import Definitions.hex_35.hex_3a.Def_Paper_RoundingCutoff
import Definitions.hex_90.hex_3b.Def_Paper_RoundingRecursion
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable
open Paper Paper.Hypergraph

theorem Paper.Hypergraph.walk_stays_in_set (H : Hypergraph) (P : Finset ℕ)
    (hclosed : ∀ u ∈ P, ∀ v ∈ H.vertices, H.primal.Adj u v → v ∈ P)
    {u v : ℕ} (hu : u ∈ H.vertices) (huP : u ∈ P) (p : H.primal.Walk u v) : v ∈ P := by sorry
