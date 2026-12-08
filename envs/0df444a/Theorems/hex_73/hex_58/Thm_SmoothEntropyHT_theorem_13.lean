-- Prove2me | Theorems.hex_73.hex_58.Thm_SmoothEntropyHT_theorem_13
-- name    : SmoothEntropyHT.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:47.681734+00:00
-- url     : https://prove2.me/theorems/735810ef-5593-5389-b3b5-ac311b71d07c
-- title:
--   Theorem 13 — the strong converse rate of quantum hypothesis testing is $R_{sc}=D(\rho\|\sigma)$
-- statement:
--   For states $\rho,\sigma$ on a finite-dimensional space, the asymptotic strong converse rate of testing $H_0:\rho$ against $H_1:\sigma$ (Definition 12) is
--   $$R_{sc}=D(\rho\|\sigma)\qquad(17).$$
--   Here $R_{sc}$ is the infimum of the real $R$ such that every sequence of tests $\Pi_n$ with $\limsup_n\frac1n\log\operatorname{Tr}\Pi_n\sigma^{\otimes n}\le-R$ has $\operatorname{Tr}(I-\Pi_n)\rho^{\otimes n}\to1$. As printed, there is no support hypothesis; when $\operatorname{supp}\rho\not\subseteq\operatorname{supp}\sigma$ both sides are $+\infty$.
--
--   Differences from the source:
--   - reading: R_sc is 'the smallest number R' with the property of Definition 12 → the infimum of the admissible real R (EReal, inf of the empty set = +inf); reason: the admissible set is upward closed and its infimum D(rho||sigma) is in general not admissible (Stein-optimal tests at fixed type I error have exponent D and type I error bounded away from 1), so 'smallest' can only mean the infimum
--   - reading: if the rate condition holds 'for some sequence of tests {Pi_n}' then the type I error tends to 1 → for every sequence of tests, the rate condition implies that the type I error tends to 1; reason: the property quantifies over test sequences; an existential reading would make every R admissible as soon as one sequence works and is not the strong converse
--   - encoding: sequences of tests indexed by n in N = {1, 2, ...} → sequences indexed by every n : ℕ (the n = 0 term is a 1x1 test); reason: the limsup and the limit do not depend on the n = 0 term
--   - encoding: R_sc and D with values in [-inf, +inf] (log 0 = -inf, +inf off support) → R_sc and D valued in EReal; reason: Lean convention for the extended reals the paper uses; same instances, no default value of R's sSup/sInf/log enters
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Theorem 13, p. 8

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences
import Definitions.hex_ce.hex_39.Def_SmoothEntropyHT_HypothesisTesting

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-- Theorem 13, Eq. (17), p. 8: for states `ρ, σ` (no support assumption), the asymptotic strong
converse rate of testing `H₀ : ρ` against `H₁ : σ` is the relative entropy,
`R_sc = D(ρ‖σ)` (both sides in `(−∞, +∞]`; both are `+∞` when `supp ρ ⊄ supp σ`). -/
theorem theorem_13 {d : Type} [Fintype d] [DecidableEq d]
    (ρ σ : Matrix d d ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    strongConverseRate ρ σ = relEnt ρ σ := by sorry

end SmoothEntropyHT
