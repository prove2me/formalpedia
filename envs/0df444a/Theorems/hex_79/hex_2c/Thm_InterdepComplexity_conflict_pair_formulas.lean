-- Prove2me | Theorems.hex_79.hex_2c.Thm_InterdepComplexity_conflict_pair_formulas
-- name    : InterdepComplexity.conflict_pair_formulas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:21:15.078385+00:00
-- url     : https://prove2.me/theorems/792c593d-d5f1-5b52-8529-79605ccfcd2e
-- title:
--   Conflicting-pair formulas for $R^*_V$, $R^*_C$, $R^*_D$ (corrected: maximum taken with 1)
-- statement:
--   Let $n=2$, $k\ge1$, $\rho$ a ratio collection and $\sigma$ any signal orderings. Then $\min_{x\in T(\sigma)}R_V(\rho,x)=\max\big(1,\max_{a\prec b}1/f(\rho_2(a),\rho_1(b))\big)$, $\min_{x\in T(\sigma)}R_C(\rho,x)=\max\big(1,\max_{a\prec b}f(1/\rho_2(a),1/\rho_1(b))\big)$ and $\min_{x\in TD(\sigma)}R(\rho,x)=\max\big(1,\max_{a\prec b}\min(1/\rho_2(a),1/\rho_1(b))\big)$, each minimum being attained.
--
--   Differences from the source:
--   - correction: $R^* = \max_{(s_1,s_2)\prec(s_1',s_2')}(\dots)$, a maximum over a possibly empty set of pairs → the maximum taken together with $1$; reason: boundary convention: with no pair $a\prec b$ (e.g. $\sigma$ empty) the printed maximum is undefined while the optimal ratio is $1$ (Corollary 2.5 and Lemma 4.15); when a pair exists the value is unchanged since each term is $\ge1$
--   - reading: $R^*_v(v)=\max\dots$ (equality of the optimal ratio) → `IsLeast` of the ratio's image: the right-hand side is attained by some $x$ and is a lower bound for all $x$; reason: this is "the minimum equals the right-hand side" without a separate infimum
--   - generalization: $R^*_v(v)$, $R^*_c(c)$, $R^*_d(v)$ of value/cost functions → any ratio collection $\rho$ and any relations $\sigma$; reason: as for Lemma 4.15
--   - encoding: $k\ge1$ (standing assumption) → hypothesis `0 < k`; reason: for $k=0$ there is no profile
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, conflicting-pair formulas (proof of Theorem 1, Section 4.2.2), p. 22 (PDF 23)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

/-- **Conflicting-pair formulas for `R*_V`, `R*_C`, `R*_D`** (corrected: maximum taken with `1`)
(Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof
of Theorem 1, Section 4.2.2, p. 22 (PDF 23)). When `n = 2`, the optimal ratios are
`R*_V = max_{a ≺ b} 1/f(ρ_2(a), ρ_1(b))`, `R*_C = max_{a ≺ b} f(1/ρ_2(a), 1/ρ_1(b))` and
`R*_D = max_{a ≺ b} min(1/ρ_2(a), 1/ρ_1(b))`, each maximum taken together with `1` (the value
when there is no pair `a ≺ b`). Each is stated as: the right-hand side is the least value of the
ratio over `T(σ)` (resp. `TD(σ)`), i.e. it is attained and it is the minimum.

**Formalization Note.** `IsLeast (R '' S) F` says `F = R(ρ, x)` for some `x ∈ S` and
`F ≤ R(ρ, y)` for all `y ∈ S`. Stated for every collection of performance ratios and every
collection of relations `σ` (value- or cost-induced `(ρ, σ)` are special cases), and `k ≥ 1`
(standing assumption; for `k = 0` there is no profile). -/
theorem conflict_pair_formulas {k : ℕ} (hk : 0 < k) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : IsRatioCollection ρ) (σ : SignalOrders 2 k) :
    IsLeast (ratioV ρ '' truthfulPolytope σ) (formulaV ρ σ) ∧
    IsLeast (ratioC ρ '' truthfulPolytope σ) (formulaC ρ σ) ∧
    IsLeast (ratioD ρ '' detTruthful σ) (formulaD ρ σ) := by sorry

end InterdepComplexity
