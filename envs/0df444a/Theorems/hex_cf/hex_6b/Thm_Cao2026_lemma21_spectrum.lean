-- Prove2me | Theorems.hex_cf.hex_6b.Thm_Cao2026_lemma21_spectrum
-- name    : Cao2026.lemma21_spectrum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:24:24.754317+00:00
-- url     : https://prove2.me/theorems/cf6b7062-6a50-52f0-8a9f-1f7cba308aa4
-- title:
--   Lemma 2.1: the spectrum of $D_4$
-- statement:
--   $\det(xI_4-D_4)=(x-1)\bigl(x-\tfrac{\sqrt{209}-3}{20}\bigr)(x-\tfrac12)\bigl(x-\tfrac{-\sqrt{209}-3}{20}\bigr)$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 2.1

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lemma21_spectrum : D4.charpoly = ∏ i, (X - C (Λ4 i)) := by sorry

end Cao2026
