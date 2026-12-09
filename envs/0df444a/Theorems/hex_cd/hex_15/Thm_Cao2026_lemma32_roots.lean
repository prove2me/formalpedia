-- Prove2me | Theorems.hex_cd.hex_15.Thm_Cao2026_lemma32_roots
-- name    : Cao2026.lemma32_roots
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:47:18.22998+00:00
-- url     : https://prove2.me/theorems/cd15f1c8-7aa0-5d3a-8560-4b2b9331d308
-- title:
--   Lemma 3.2: four roots of $Q$ in the intervals (9)
-- statement:
--   $Q$ has roots $\lambda_2\in(0.70,0.71)$, $\lambda_3\in(-0.42,-0.41)$, $\lambda_4\in(-0.60,-0.59)$, $\lambda_5\in(-0.70,-0.69)$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 3.2, (9)

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lemma32_roots : ∃ l2 l3 l4 l5 : ℝ,
    l2 ∈ Set.Ioo (70 / 100) (71 / 100) ∧ l3 ∈ Set.Ioo (-42 / 100) (-41 / 100) ∧
    l4 ∈ Set.Ioo (-60 / 100) (-59 / 100) ∧ l5 ∈ Set.Ioo (-70 / 100) (-69 / 100) ∧
    Q5.eval l2 = 0 ∧ Q5.eval l3 = 0 ∧ Q5.eval l4 = 0 ∧ Q5.eval l5 = 0 := by sorry

end Cao2026
