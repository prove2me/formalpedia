-- Prove2me | Theorems.hex_b1.hex_b7.Thm_Prove2MeTokenChromatic_counterexample
-- name    : Prove2MeTokenChromatic.counterexample
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-02T05:07:51.650935+00:00
-- url     : https://prove2.me/theorems/b1b78f64-2afc-553c-a4f8-f3f464aed9a4
-- title:
--   An eleven-vertex graph with a strictly lower two-token chromatic number
-- statement:
--   There is a graph on eleven vertices with chromatic number six whose graph of unordered two-token configurations has chromatic number five. [Original source](https://doi.org/10.1016/j.disc.2025.114951) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fernandes-two-token-chromatic/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fernandes-two-token-chromatic/REVIEW.md)
-- source:
--   Fernandes, Lintzmayer, Peña, Santos, Trujillo-Negrete and Zamora, Conjecture A.1, https://doi.org/10.1016/j.disc.2025.114951

import Definitions.hex_1f.hex_9f.Def_Prove2MeTokenChromatic

open Prove2MeTokenChromatic

open scoped BigOperators

theorem Prove2MeTokenChromatic.counterexample  :
    ∃ G : SimpleGraph (Fin 11), G.chromaticNumber = 6 ∧ (tokenGraph G).chromaticNumber = 5 := by sorry
