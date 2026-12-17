-- Prove2me | Theorems.hex_aa.hex_66.Thm_Sublemma_Wikipedia_wikipedia_babai_s_problem
-- name    : Sublemma.Wikipedia.wikipedia_babai_s_problem
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:07.68538+00:00
-- url     : https://prove2.me/theorems/aa661029-f099-5da4-865d-c308ce0126f4
-- title:
--   Undirected Cayley sets in the cyclic group of order five
-- statement:
--   # Undirected Cayley sets in the cyclic group of order five
--
--   Source: https://en.wikipedia.org/wiki/Babai%27s_problem
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   We verify a strengthened form of the undirected cyclic order-five
--   case: if two Cayley graphs are isomorphic, some nonzero multiplier
--   takes the first connection set to the second. Such an automorphism
--   permutes the characters by composition.
-- source:
--   https://en.wikipedia.org/wiki/Babai%27s_problem

import Mathlib
import Definitions.hex_b5.hex_61.Def_Sublemma_Rem_wikipedia_babai_s_problem

set_option autoImplicit false

open Problem

namespace Sublemma.Wikipedia
theorem wikipedia_babai_s_problem : ∀ (S T : Finset (Fin 5)) (hS : 0 ∉ S) (hT : 0 ∉ T) (sS : symmetric S) (sT : symmetric T) (f : Fin 5 ≃ Fin 5) (hf : ∀ x y, y - x ∈ S ↔ f y - f x ∈ T),
    ∃ u : Fin 5, u ≠ 0 ∧ ∀ x : Fin 5, x ∈ S ↔ u * x ∈ T := by sorry
end Sublemma.Wikipedia
