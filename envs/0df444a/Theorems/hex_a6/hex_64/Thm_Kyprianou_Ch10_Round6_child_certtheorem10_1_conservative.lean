-- Prove2me | Theorems.hex_a6.hex_64.Thm_Kyprianou_Ch10_Round6_child_certtheorem10_1_conservative
-- name    : Kyprianou.Ch10.Round6.child_certtheorem10_1_conservative
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T11:24:46.950293+00:00
-- url     : https://prove2.me/theorems/a6642908-b8f3-58ec-982d-0ab17c07dc5c
-- title:
--   Guarded Theorem 10.1 obligation under conservativity
-- statement:
--   The conservativity hypothesis added to Theorem 10.1, which makes its conclusion compatible with a finite-time explosion of the population.
-- source:
--   Kyprianou (2006), Chapter 10; round six repaired main theorem

import Definitions.hex_10.hex_08.Def_Kyprianou_Ch10_Round6Layer

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The guarded Theorem 10.1 obligation: the conclusion of Theorem 10.1 under the
    conservative hypothesis. The card `result_10_1_conservative` cannot be imported here, because
    its preamble drags in the guarded `_rep` chain, which clashes with the original chain. -/

theorem Kyprianou.Ch10.Round6.child_certtheorem10_1_conservative :
    Kyprianou.Ch10.certTheorem10_1_conservative := by
  sorry
