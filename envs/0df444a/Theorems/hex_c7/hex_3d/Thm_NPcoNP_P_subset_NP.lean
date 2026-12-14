-- Prove2me | Theorems.hex_c7.hex_3d.Thm_NPcoNP_P_subset_NP
-- name    : NPcoNP.P_subset_NP
-- status  : Proved
-- author  : @LG
-- created : 2026-12-13T00:55:49.978096+00:00
-- url     : https://prove2.me/theorems/c73dbcc6-5dc9-524e-bc5a-8b4640c8ef44
-- title:
--   Textbook — P ⊆ NP
-- statement:
--   P is contained in NP: a polynomial-time decider yields a verifier that ignores the certificate. A textbook fact (formal-conjectures).
-- source:
--   https://lefttosolve.com/p/ComplexityTheory.NP_ne_coNP ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_c3.hex_fc.Def_FC_BitstringEncoding
import Definitions.hex_a9.hex_f0.Def_FC_Complexity

namespace NPcoNP
open Set
theorem P_subset_NP : P ⊆ NP := by sorry
end NPcoNP
