-- Prove2me | Theorems.hex_54.hex_9a.Thm_Young_Hybrid_mul_fam
-- name    : Young.Hybrid.mul_fam
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.267654+00:00
-- url     : https://prove2.me/theorems/549af16e-958a-530e-884b-ba1fc38dfa48
-- title:
--   Scalar multiplication commutes with the family sum
-- statement:
--   For a constant $c$, $c\cdot\sum_{q\in Q_s}\sum_{\chi,\theta} f(q,\chi,\theta)=\sum_{q}\sum_{\chi,\theta} c\,f(q,\chi,\theta)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L45-L48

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
variable {Qs : Finset ℕ} {k : ℕ}

theorem Young.Hybrid.mul_fam {R : Type*} [NonUnitalNonAssocSemiring R] (c : R)
    (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → R) :
    c * fam Qs k f = fam Qs k (fun q χ θ ↦ c * f q χ θ) := by sorry
