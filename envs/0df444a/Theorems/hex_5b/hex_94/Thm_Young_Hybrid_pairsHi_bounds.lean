-- Prove2me | Theorems.hex_5b.hex_94.Thm_Young_Hybrid_pairsHi_bounds
-- name    : Young.Hybrid.pairsHi_bounds
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:09.179021+00:00
-- url     : https://prove2.me/theorems/5b9479a8-7cde-5557-9124-a11e9132e541
-- title:
--   Bounds for the upper pairs set
-- statement:
--   Every $(a,b)$ in pairsHi$(N)$ satisfies $1\le b\le\lfloor N/a\rfloor$ and $1\le a\le\lfloor\sqrt N\rfloor$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L171-L188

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

theorem Young.Hybrid.pairsHi_bounds {N : ℝ} : ∀ p ∈ pairsHi N,
    (1 ≤ p.2 ∧ p.2 ≤ ⌊N / p.1⌋₊) ∧ (1 ≤ p.1 ∧ p.1 ≤ ⌊Real.sqrt N⌋₊) := by sorry
