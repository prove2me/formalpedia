-- Prove2me | Theorems.hex_85.hex_fa.Thm_Cao2026_lemma32
-- name    : Cao2026.lemma32
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:47:05.17755+00:00
-- url     : https://prove2.me/theorems/85fafec6-9ba7-5081-ae2a-eaeb547b03e3
-- title:
--   Lemma 3.2: the characteristic polynomial of $D_5$
-- statement:
--   $\det(xI_5-D_5)=\tfrac1{65536}(x-1)Q(x)$ with $Q(x)=65536x^4+65536x^3-16640x^2-32704x-7973$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Lemma 3.2

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lemma32 : D5.charpoly = C (1 / 65536 : ℝ) * ((X - 1) * Q5) := by sorry

end Cao2026
