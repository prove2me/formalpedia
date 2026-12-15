-- Prove2me | Theorems.hex_b0.hex_79.Thm_Young_Hybrid_sum_liftCoeff_prime
-- name    : Young.Hybrid.sum_liftCoeff_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:02.796769+00:00
-- url     : https://prove2.me/theorems/b079f824-32c9-5cff-9f2d-f97c91e81734
-- title:
--   Reindexing a sum over lifted coefficients
-- statement:
--   For a prime $p$ and $F$ with $F(0,y)=0$, $$\sum_{y\in\mathcal P(Np)}F(\tilde\gamma(y),y)=\sum_{x\in\mathcal P(N),\;p\nmid x_1x_2}F(\gamma(x),(px_1,x_2)),$$ where $\tilde\gamma$ is the lift of $\gamma$ (liftCoeff) and $\mathcal P(M)$ is the set of pairs $(a,b)$ with $ab\le M$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `MonoN`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/MonoN.lean#L102-L133

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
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

theorem Young.Hybrid.sum_liftCoeff_prime {β : Type*} [AddCommMonoid β] {N : ℝ} {p : ℕ} (hp : p.Prime)
    (γ : ℕ × ℕ → ℂ) (F : ℂ → ℕ × ℕ → β) (hF : ∀ y, F 0 y = 0) :
    ∑ y ∈ pairs (N * p), F (liftCoeff N p γ y) y =
      ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), F (γ x) (p * x.1, x.2) := by sorry
