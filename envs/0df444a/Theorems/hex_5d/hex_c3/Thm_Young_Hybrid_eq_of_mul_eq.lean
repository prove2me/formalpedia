-- Prove2me | Theorems.hex_5d.hex_c3.Thm_Young_Hybrid_eq_of_mul_eq
-- name    : Young.Hybrid.eq_of_mul_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:47.63925+00:00
-- url     : https://prove2.me/theorems/5dc3ac54-9392-53ea-b0e0-cca2db123b88
-- title:
--   On coprime pairs, a1b2 = a2b1 forces (a1, b1) = (a2, b2)
-- statement:
--   On coprime pairs, $a_1b_2 = a_2b_1$ forces $(a_1, b_1) = (a_2, b_2)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Orthogonality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Orthogonality.lean#L108-L116

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.eq_of_mul_eq {x y : ℕ × ℕ} (hx : Nat.Coprime x.1 x.2) (hy : Nat.Coprime y.1 y.2)
    (h : x.1 * y.2 = y.1 * x.2) : x = y := by sorry
