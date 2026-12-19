-- Prove2me | Theorems.hex_a3.hex_c0.Thm_DerivativeChainDenseCoefficientLeakage_actual_coefficient_root_tuple
-- name    : DerivativeChainDenseCoefficientLeakage.actual_coefficient_root_tuple
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:30:44.699692+00:00
-- url     : https://prove2.me/theorems/a3c02a1b-7e8c-5b68-beac-d1c34badc391
-- title:
--   A derivative chain bounded by centered coefficient radii
-- statement:
--   Let $p\in\mathbb C[X]$ be monic of degree $n\ge1$ with centroid of roots $\bar p$, and let $q(X)=p(X+\bar p)$. Put $\rho_m=\Big(|[X^{n-m}]q|\big/\binom nm\Big)^{1/m}$.
--
--   **Claim.** There are $z_1,\dots,z_n$ with $p^{(n-m)}(z_m)=0$, $z_1=\bar p$ and $|z_m-\bar p|\le\rho_m$ for every $m$, and
--   $$\sum_{m=1}^{n-1}|z_{m+1}-z_m|\le\rho_n+2\sum_{m=2}^{n-1}\rho_m .$$
-- source:
--   Derivative-chain formalization, Lean module ActualCoefficientTuple (October 2026).

import Mathlib
import Definitions.hex_1f.hex_80.Def_DerivativeChainAnalytic_DenseCoefficientStatements
import Definitions.hex_51.hex_7e.Def_DerivativeChainContinuation_CenteredSource
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
end DerivativeChainDenseCoefficientLeakage
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
open DerivativeChainDenseCoefficientLeakage

theorem DerivativeChainDenseCoefficientLeakage.actual_coefficient_root_tuple (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree=n) (hpos : 0<n) :
    ∃ z : Fin n → ℂ,
      (∀ i,((derivative^[n-(i.val+1)]) p).eval (z i)=0) ∧
      z ⟨0,hpos⟩=rootCentroid p ∧
      (∀ i,‖z i-rootCentroid p‖ ≤ jetRadius p (i.val+1)) ∧
      chainCost z ≤ coefficientBudget p := by sorry
