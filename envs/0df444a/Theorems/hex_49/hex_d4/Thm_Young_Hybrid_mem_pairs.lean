-- Prove2me | Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
-- name    : Young.Hybrid.mem_pairs
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:08.717492+00:00
-- url     : https://prove2.me/theorems/49d45b38-6724-553b-9637-a74eed4f3712
-- title:
--   Description of the pairs set
-- statement:
--   If $(a,b)$ is in the pairs set for $N$, then $a,b\ge1$ and $ab\le N$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L153-L158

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

theorem Young.Hybrid.mem_pairs {N : ℝ} {p : ℕ × ℕ} (hp : p ∈ pairs N) :
    1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * p.2 ≤ N := by sorry
