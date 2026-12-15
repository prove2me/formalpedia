-- Prove2me | Theorems.hex_a4.hex_fb.Thm_Young_Hybrid_betaNormSq_nonneg
-- name    : Young.Hybrid.betaNormSq_nonneg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.554577+00:00
-- url     : https://prove2.me/theorems/a4fb376e-b735-5a3c-81f4-8930488a6404
-- title:
--   Nonnegativity of the dual norm
-- statement:
--   The dual norm $\sum_q\sum_{\chi,\theta}\int|\beta|^2$ (betaNormSq) is nonnegative.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L161-L163

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ}

theorem Young.Hybrid.betaNormSq_nonneg (Qs : Finset ℕ) (T : ℝ) (β : Coef k) : 0 ≤ betaNormSq Qs k T β := by sorry
