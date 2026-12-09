-- Prove2me | Theorems.hex_63.hex_9d.Thm_Cao2026_lemma32_spectrum
-- name    : Cao2026.lemma32_spectrum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:47:30.605635+00:00
-- url     : https://prove2.me/theorems/639daafa-84fa-5382-b4d9-dfcffb95031c
-- title:
--   Lemma 3.2: the real spectrum of $D_5$ and $\lambda_2+\lambda_5>0$
-- statement:
--   There are reals $1,\lambda_2,\dots,\lambda_5$ with $\det(xI_5-D_5)=(x-1)\prod_{i=2}^5(x-\lambda_i)$, each $\lambda_i$ in its interval of (9), and $\lambda_2+\lambda_5>0$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 3.2

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lemma32_spectrum : ∃ Λ : Fin 5 → ℝ, D5.charpoly = ∏ i, (X - C (Λ i)) ∧ Λ 0 = 1 ∧
    Λ 1 ∈ Set.Ioo (70 / 100) (71 / 100) ∧ Λ 2 ∈ Set.Ioo (-42 / 100) (-41 / 100) ∧
    Λ 3 ∈ Set.Ioo (-60 / 100) (-59 / 100) ∧ Λ 4 ∈ Set.Ioo (-70 / 100) (-69 / 100) ∧
    0 < Λ 1 + Λ 4 := by sorry

end Cao2026
