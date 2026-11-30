-- Prove2me | Theorems.hex_96.hex_0d.Thm_Paper_Hypergraph_component_contained_in_induced_component
-- name    : Paper.Hypergraph.component_contained_in_induced_component
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:06:20.414631+00:00
-- url     : https://prove2.me/theorems/960d8504-ed7e-4b8f-ab2e-9d49aaaa4397
-- title:
--   Hypergraph: component contained in induced component
-- statement:
--   The Hypergraph construction uses the component contained in induced component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/lnz/sparse-incidence-homomorphisms/blob/eaaead474600dd01474cf7d9504262daa49db386/Paper/RoundingRecursion.lean#L46-L64
-- source:
--   https://github.com/lnz/sparse-incidence-homomorphisms/blob/eaaead474600dd01474cf7d9504262daa49db386/Paper/RoundingRecursion.lean#L46-L64

import Definitions.hex_35.hex_3a.Def_Paper_RoundingCutoff
import Definitions.hex_90.hex_3b.Def_Paper_RoundingRecursion
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable
open Paper Paper.Hypergraph

theorem Paper.Hypergraph.component_contained_in_induced_component (H : Hypergraph) {R T K : Finset ℕ}
    (hK : K ∈ (H.induce R).components) (hKT : K ⊆ T) :
    ∃ L ∈ (H.induce T).components, K ⊆ L := by sorry
