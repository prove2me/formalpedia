-- Prove2me | Theorems.hex_58.hex_56.Thm_Young_Hybrid_youngNorm_le_of_self
-- name    : Young.Hybrid.youngNorm_le_of_self
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:05.057749+00:00
-- url     : https://prove2.me/theorems/58565fbf-4534-5da3-aeea-5acbb11571b6
-- title:
--   Self-improving bound for the optimal constant
-- statement:
--   If $youngSum \Theta  \le  (\Delta /2 + E) \|\alpha \|^2$ for all $\alpha $, then $\Delta  \le  2E$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Norm`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Norm.lean#L57-L63

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel} {Q T N D D' : ℝ} {k : ℕ}

theorem Young.Hybrid.youngNorm_le_of_self (h : ∃ D, 0 ≤ D ∧ YoungBound Θ Q k T N D) {E : ℝ} (hE : 0 ≤ E)
    (hself : YoungBound Θ Q k T N (youngNorm Θ Q k T N / 2 + E)) :
    YoungBound Θ Q k T N (2 * E) := by sorry
