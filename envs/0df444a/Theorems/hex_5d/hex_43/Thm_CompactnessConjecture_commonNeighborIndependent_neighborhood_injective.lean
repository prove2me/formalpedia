-- Prove2me | Theorems.hex_5d.hex_43.Thm_CompactnessConjecture_commonNeighborIndependent_neighborhood_injective
-- name    : CompactnessConjecture.commonNeighborIndependent_neighborhood_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:36.289699+00:00
-- url     : https://prove2.me/theorems/5d434adc-92ad-4c84-a6bd-e03e42481c65
-- title:
--   CompactnessConjecture.commonNeighborIndependent_neighborhood_injective
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open CompactnessConjecture
noncomputable section
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]

theorem CompactnessConjecture.commonNeighborIndependent_neighborhood_injective
    (G : SimpleGraph V) (vertices : Finset V)
    (hindependent : CommonNeighborIndependent G vertices) :
    Function.Injective
      (fun pair :
        (Σ x : {x : V // x ∈ vertices},
          G.neighborSet (x : V)) =>
          (pair.2 : V)) := by sorry
