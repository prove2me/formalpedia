-- Prove2me | Theorems.hex_d6.hex_8b.Thm_InterdepComplexity_lemma_2_1
-- name    : InterdepComplexity.lemma_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:20:42.562469+00:00
-- url     : https://prove2.me/theorems/d68bb980-9ea6-5657-a359-9fb8f79f1cdd
-- title:
--   Lemma 2.1: every ratio collection is induced by increasing values and by decreasing costs
-- statement:
--   Let $\rho_i(s)\in(0,1]$ for all $i,s$, with some agent $i$ having $\rho_i(s)=1$ at every profile $s$. Then there are positive value functions $v$, strictly increasing in every signal, with $v_i(s)/\max_j v_j(s)=\rho_i(s)$, and positive cost functions $c$, strictly decreasing in every signal, with $\min_j c_j(s)/c_i(s)=\rho_i(s)$.
--
--   Differences from the source:
--   - reading: "increasing value (resp. decreasing cost) functions" → strictly increasing values / strictly decreasing costs in every coordinate (`IsStrictlyIncreasing`, `IsStrictlyDecreasing`); reason: the proof's construction $v_i(s)=\rho_i(s)/(r^*(\rho)/2)^{\|s\|_1}$ is strict, and Section 5 needs $\sigma_i(s_{-i})=\{s_i<s_i'\}$; the strict reading implies the non-decreasing one
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 2.1, p. 4 (PDF 5)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses

namespace InterdepComplexity

/-- **Lemma 2.1** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Lemma 2.1, p. 4 (PDF 5)). Given ratios `ρ_i(s) ∈ (0, 1]` such that every
profile has an agent with `ρ_i(s) = 1`, there exist increasing value functions inducing `ρ`
(`v_i(s) / max_j v_j(s) = ρ_i(s)`) and decreasing cost functions inducing `ρ`
(`min_j c_j(s) / c_i(s) = ρ_i(s)`).

**Formalization Note.** "Increasing" is read strictly (raising any signal strictly raises every
value; costs strictly fall), which the proof's construction `v_i(s) = ρ_i(s)/(r*(ρ)/2)^{‖s‖₁}`
gives and which the uses in Section 5 need (`σ_i(s_{-i}) = {s_i < s'_i}`); it implies the
non-decreasing reading. Values and costs are positive reals. -/
theorem lemma_2_1 {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ) :
    (∃ v : Fin n → Profile n k → ℝ, (∀ i s, 0 < v i s) ∧ IsStrictlyIncreasing v ∧
      valueRatios v = ρ) ∧
    (∃ c : Fin n → Profile n k → ℝ, (∀ i s, 0 < c i s) ∧ IsStrictlyDecreasing c ∧
      costRatios c = ρ) := by sorry

end InterdepComplexity
