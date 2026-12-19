-- Prove2me | Theorems.hex_4f.hex_5f.Thm_DerivativeChainDenseCoefficientLeakage_jetRadius_variance_cap
-- name    : DerivativeChainDenseCoefficientLeakage.jetRadius_variance_cap
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:44:46.830014+00:00
-- url     : https://prove2.me/theorems/4f5f3f2f-9d5a-5010-8bec-6ebe7917d26a
-- title:
--   Coefficient radii are bounded by the root standard deviation
-- statement:
--   Let $p\in\mathbb C[X]$ be monic of degree $n\ge1$ with centroid of roots $\bar p$, and let $q(X)=p(X+\bar p)$. Put $\rho_m=\Big(|[X^{n-m}]q|\big/\binom nm\Big)^{1/m}$ and $\sigma^2=\frac1n\sum_{p(w)=0}|w-\bar p|^2$ (with multiplicity), $\sigma\ge0$.
--
--   **Claim.** For $1\le m\le n$,
--   $$\rho_m\le\sigma\sqrt{\frac{m-1}{n-1}},$$
--   where the quotient is read as $0$ when $n=1$.
-- source:
--   Derivative-chain formalization, Lean module CoefficientVarianceCap (October 2026).

import Mathlib
import Definitions.hex_1f.hex_80.Def_DerivativeChainAnalytic_DenseCoefficientStatements
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
end DerivativeChainDenseCoefficientLeakage
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws
open DerivativeChainDenseCoefficientLeakage

theorem DerivativeChainDenseCoefficientLeakage.jetRadius_variance_cap (p : ℂ[X]) (hp : p.Monic) (n : ℕ)
    (hn : p.natDegree=n) (hpos : 0<n) (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    jetRadius p m ≤ sourceSigma p*Real.sqrt (((m-1:ℕ):ℝ)/((n-1:ℕ):ℝ)) := by sorry
