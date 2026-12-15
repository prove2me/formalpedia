-- Prove2me | Theorems.hex_76.hex_c8.Thm_Young_Hybrid_continuous_lamTheta
-- name    : Young.Hybrid.continuous_lamTheta
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:09.210779+00:00
-- url     : https://prove2.me/theorems/76c80ac9-ba77-5acd-a217-557c7a2a5075
-- title:
--   Continuity of the selected coefficients
-- statement:
--   For a selection $\Theta$, characters $\chi,\theta$ and a pair $p$, the coefficient $t\mapsto\lambda_\Theta(\chi,\theta;t,p)$ is continuous.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L439-L444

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

theorem Young.Hybrid.continuous_lamTheta (Θ : ThetaSel) {q k : ℕ} (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ k) (p : ℕ × ℕ) : Continuous fun t ↦ lamΘ Θ χ θ t p := by sorry
