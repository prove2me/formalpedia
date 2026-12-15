-- Prove2me | Theorems.hex_c5.hex_2d.Thm_Young_Hybrid_norm_eit
-- name    : Young.Hybrid.norm_eit
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:08.209398+00:00
-- url     : https://prove2.me/theorems/c52df2e2-a956-54c0-9083-fc1145ae1c3f
-- title:
--   n^{it} has modulus one
-- statement:
--   For real $t$ and $n\in\mathbb N$, $|n^{it}|=1$, where $n^{it}=\exp(it\log n)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L127-L127

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.norm_eit (t : ℝ) (n : ℕ) : ‖eit t n‖ = 1 := by sorry
