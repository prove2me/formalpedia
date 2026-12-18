-- Prove2me | Theorems.hex_be.hex_55.Thm_InterdepComplexity_corollary_2_5
-- name    : InterdepComplexity.corollary_2_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:16:11.956308+00:00
-- url     : https://prove2.me/theorems/be5572e8-91a9-5b80-950e-8e125d597456
-- title:
--   Corollary 2.5: $1\le R^*_V\le R^*_C\le R^*_D$ (corrected: optimal ratios are minima)
-- statement:
--   For $n\ge1$ agents, $k\ge1$ signals, ratios $\rho_i(s)\in(0,1]$ and any signal orderings $\sigma$: $1\le R^*_V(\rho,\sigma)\le R^*_C(\rho,\sigma)\le R^*_D(\rho,\sigma)$, where the optimal ratios are the minima of $R_V$, $R_C$ over $T(\sigma)$ and of $R$ over $TD(\sigma)$.
--
--   Differences from the source:
--   - correction: $R^*_V,R^*_C,R^*_D$ defined with $\max_{x}$ (displays on p. 7) → $\min$ over $T(\sigma)$ / $TD(\sigma)$ (`optV`, `optC`, `optD`, infimum, attained); reason: typo: p. 2 calls them the *smallest (i.e., optimal)* ratios and Table 2 (p. 8) defines Val/Cst/Det as *minimizing*; with max the ratio $R^*_D$ of Theorems 4–5 would be unbounded and meaningless
--   - generalization: $\sigma$ induced by values or costs → any collection of relations $\sigma_i(s_{-i})$; reason: the proof uses only $TD(\sigma)\subseteq T(\sigma)$ and Lemma 2.4; induced orderings are a special case
--   - generalization: $\rho$ the performance ratios of eq. (ρ) (values in $(0,1]$ with some agent at $1$ at every profile) → any table with $\rho_i(s)\in(0,1]$; reason: $1\le R_V$ needs only $\langle x(s),\rho(s)\rangle\le1$, which holds for $\rho\le1$; the paper's ratios are a special case
--   - encoding: standing assumptions $n\ge1$, $k\ge1$ (p. 4) → hypotheses `0 < n`, `0 < k`; reason: for $n=0$ or $k=0$ there are no allocation rules or no profiles
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Corollary 2.5, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios

namespace InterdepComplexity

/-- **Corollary 2.5** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Corollary 2.5, p. 7 (PDF 8)). For all parameters `(ρ, σ)`,
`1 ≤ R*_V(ρ, σ) ≤ R*_C(ρ, σ) ≤ R*_D(ρ, σ)`.

**Formalization Note.** The optimal ratios are minima over `T(σ)` / `TD(σ)` (the printed
`max` corrected, see `optV`). Parameters: `n ≥ 1` agents and `k ≥ 1` signals (standing
assumptions), ratios `ρ_i(s) ∈ (0, 1]` (eq. (ρ)) and any collection of signal orderings `σ`
(the paper's `σ` are those induced by values or costs, a special case). -/
theorem corollary_2_5 {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (ρ : Fin n → Profile n k → ℝ)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) (σ : SignalOrders n k) :
    1 ≤ optV ρ σ ∧ optV ρ σ ≤ optC ρ σ ∧ optC ρ σ ≤ optD ρ σ := by sorry

end InterdepComplexity
