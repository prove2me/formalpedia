-- Prove2me | Theorems.hex_d7.hex_66.Thm_InterdepComplexity_lemma_5_1
-- name    : InterdepComplexity.lemma_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:21:31.925294+00:00
-- url     : https://prove2.me/theorems/d7665680-c1d7-5840-b38f-19ead947512f
-- title:
--   Lemma 5.1: ratios close to 1 are induced by increasing SOS values and decreasing SOS costs
-- statement:
--   Let $\rho$ be a ratio collection with $\rho_i(s)\ge1-1/((nk)^2+1)$ for all $i,s$. Then there are positive, strictly increasing, SOS value functions inducing $\rho$, and positive, strictly decreasing, SOS cost functions inducing $\rho$.
--
--   Differences from the source:
--   - reading: "increasing value functions (resp. decreasing cost functions)" → strictly increasing values / strictly decreasing costs in every signal (`IsStrictlyIncreasing`, `IsStrictlyDecreasing`); reason: the same word and reading as Lemma 2.1, and Corollaries 5.4 and 5.6 use it through $\sigma_i(s_{-i})=\{s_i<s'_i\}$; it implies the non-decreasing reading. At the boundary $r^*(\rho)=1-1/((nk)^2+1)$ the proof's $v_i(s)=\rho_i(s)(a_\ell+1)$ can tie, but $\rho_i(s)(a_\ell+1+\eta\ell)$ with $0<\eta<1/(2nk)$ is strictly increasing and SOS
--   - reading: "performance ratios $\rho$" → a ratio collection: $\rho_i(s)\in(0,1]$, some agent with ratio $1$ at each profile; reason: ratios induced by values have this form (eq. (ρ), Lemma 2.1)
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 5.1, p. 27 (PDF 28)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses

namespace InterdepComplexity

/-- **Lemma 5.1** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Lemma 5.1, p. 27 (PDF 28)). Given performance ratios `ρ` with
`r*(ρ) = min_{i,s} ρ_i(s) ≥ 1 − 1/((nk)² + 1)`, one can construct increasing value functions
(resp. decreasing cost functions) which are SOS and induce `ρ`.

**Formalization Note.** "Performance ratios" are a collection with `ρ_i(s) ∈ (0, 1]` and some
agent with ratio `1` at each profile (`IsRatioCollection`, as in Lemma 2.1). "Increasing"
("decreasing") is read strictly, as in Lemma 2.1 (raising any signal strictly raises every value;
costs strictly fall); it implies the non-decreasing (non-increasing) reading, and Corollaries 5.4
and 5.6 use it through `σ_i(s_{-i}) = {s_i < s'_i}`. At the boundary `r*(ρ) = 1 − 1/((nk)²+1)` the
proof's `v_i(s) = ρ_i(s)(a_ℓ + 1)` can tie, but `v_i(s) = ρ_i(s)(a_ℓ + 1 + ηℓ)` with
`0 < η < 1/(2nk)` is strictly increasing and SOS (the level intervals stay strictly ordered
because `r*(ℓ+1) − ℓ > 0` for `ℓ < (nk)²`). Values and costs are positive reals. -/
theorem lemma_5_1 {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ)
    (hr : ∀ i s, 1 - 1 / (((n * k : ℕ) : ℝ) ^ 2 + 1) ≤ ρ i s) :
    (∃ v : Fin n → Profile n k → ℝ, (∀ i s, 0 < v i s) ∧ IsStrictlyIncreasing v ∧ IsSOSValues v ∧
      valueRatios v = ρ) ∧
    (∃ c : Fin n → Profile n k → ℝ, (∀ i s, 0 < c i s) ∧ IsStrictlyDecreasing c ∧ IsSOSCosts c ∧
      costRatios c = ρ) := by sorry

end InterdepComplexity
