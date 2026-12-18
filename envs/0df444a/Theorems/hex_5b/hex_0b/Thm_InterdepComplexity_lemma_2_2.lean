-- Prove2me | Theorems.hex_5b.hex_0b.Thm_InterdepComplexity_lemma_2_2
-- name    : InterdepComplexity.lemma_2_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:16:03.286264+00:00
-- url     : https://prove2.me/theorems/5b0b2534-08dd-5961-9666-6f15ef2b64dc
-- title:
--   Lemma 2.2 (adapted from [RT16]): truthful implementability iff monotonicity (2), goods and chores
-- statement:
--   Let $x$ be an allocation rule ($x_i(s)\in[0,1]$, $\sum_i x_i(s)=1$). For positive value functions $v$ (good), $x$ can be implemented truthfully — there are payments $p_i(b)\ge0$ satisfying (IC) and (IR) — if and only if $x_i(s_i,s_{-i})\le x_i(s_i',s_{-i})$ for all $i$, $s_{-i}$ and $(s_i,s_i')\in\sigma_i(s_{-i})$, where $\sigma$ is induced by $v$. The same equivalence holds for positive cost functions $c$ (chore), with $\sigma$ induced by $c$. No monotonicity of $v$ or $c$ is assumed.
--
--   Differences from the source:
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 2.2 (adapted from [RT16]), p. 5 (PDF 6)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_1f.hex_a5.Def_InterdepComplexity_Truthfulness

namespace InterdepComplexity

/-- **Lemma 2.2 (adapted from [RT16])** (Loiseau, Mauras and Xu, Complexity of Auctions with
Interdependence, arXiv:2603.18668v1, Lemma 2.2, p. 5 (PDF 6)). An allocation rule `x` can be
implemented truthfully (payments `p_i ≥ 0` satisfying (IC) and (IR)) if and only if it satisfies
the monotonicity property (2): `x_i(s_i, s_{-i}) ≤ x_i(s'_i, s_{-i})` for all `i`, `s_{-i}` and
`(s_i, s'_i) ∈ σ_i(s_{-i})`. Both settings: a good with value functions `v` (σ of eq. (σ) from
`v`) and a chore with cost functions `c` (σ from `c`). No monotonicity of `v` or `c` is assumed.

**Formalization Note.** `x` is an allocation rule (`x_i(s) ∈ [0,1]`, eq. (1)); values and costs
are arbitrary positive reals; utilities are expected utilities (truthfulness in expectation). -/
theorem lemma_2_2 {n k : ℕ} (x : AllocRule n k) (hx : IsAllocRule x) :
    (∀ v : Fin n → Profile n k → ℝ, (∀ i s, 0 < v i s) →
      (ImplementableGood v x ↔ IsMonotoneFor (valueOrders v) x)) ∧
    (∀ c : Fin n → Profile n k → ℝ, (∀ i s, 0 < c i s) →
      (ImplementableChore c x ↔ IsMonotoneFor (costOrders c) x)) := by sorry

end InterdepComplexity
