-- Prove2me | Theorems.hex_8f.hex_5f.Thm_Cao2026_lemma21_traces
-- name    : Cao2026.lemma21_traces
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:44:52.942893+00:00
-- url     : https://prove2.me/theorems/8f5fb6c1-4f5e-5c6e-a562-aa8b2a0f2e21
-- title:
--   Lemma 2.1: power sums of $D_4$
-- statement:
--   $\operatorname{tr}D_4=6/5$, $\operatorname{tr}D_4^2=117/50$ and $\operatorname{tr}D_4^3=81/125$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 2.1, equation (2)

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lemma21_traces :
    D4.trace = 6 / 5 ∧ (D4 ^ 2).trace = 117 / 50 ∧ (D4 ^ 3).trace = 81 / 125 := by sorry

end Cao2026
