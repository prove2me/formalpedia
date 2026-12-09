-- Prove2me | Theorems.hex_8c.hex_57.Thm_Cao2026_lemma21_order
-- name    : Cao2026.lemma21_order
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:24:44.521038+00:00
-- url     : https://prove2.me/theorems/8c57a6a2-e544-5673-a29d-804a09bd3435
-- title:
--   Lemma 2.1: ordering of the eigenvalues of $D_4$
-- statement:
--   $1>\lambda_2>\tfrac12=\lambda_3>0>\lambda_4>-1$ for $\lambda_2=(\sqrt{209}-3)/20$, $\lambda_4=(-\sqrt{209}-3)/20$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 2.1

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lemma21_order :
    Λ4 1 < 1 ∧ 1 / 2 < Λ4 1 ∧ Λ4 2 = 1 / 2 ∧ Λ4 3 < 0 ∧ -1 < Λ4 3 := by sorry

end Cao2026
