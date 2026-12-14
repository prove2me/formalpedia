-- Prove2me | Theorems.hex_75.hex_b0.Thm_PBPP_P_subset_BPP
-- name    : PBPP.P_subset_BPP
-- status  : Proved
-- author  : @LG
-- created : 2026-12-13T01:02:38.619152+00:00
-- url     : https://prove2.me/theorems/75b0ec1d-4339-5799-8196-00f14d094de5
-- title:
--   Textbook — P ⊆ BPP
-- statement:
--   P is contained in BPP: a deterministic polynomial-time decider yields a randomized decider that ignores the random bits (success probability 1 >= 2/3). A textbook fact (formal-conjectures).
-- source:
--   https://lefttosolve.com/p/ComplexityTheory.P_eq_BPP ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_77.hex_d7.Def_PBPP_BitstringEncoding
import Definitions.hex_83.hex_85.Def_PBPP_Complexity

namespace PBPP
open Set
theorem P_subset_BPP : P ⊆ BPP := by sorry
end PBPP
