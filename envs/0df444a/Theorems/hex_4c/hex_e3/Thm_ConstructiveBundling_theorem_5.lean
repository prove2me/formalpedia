-- Prove2me | Theorems.hex_4c.hex_e3.Thm_ConstructiveBundling_theorem_5
-- name    : ConstructiveBundling.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:07.542508+00:00
-- url     : https://prove2.me/theorems/4ce32179-556e-55b8-a495-c90c572bd496
-- title:
--   Theorem 5 — additive values: the nested chain by endpoint ratios (corrected: $v(\{j\}, \overline t) > 0$)
-- statement:
--   Suppose Assumptions 1 and 2 hold, the valuation is additive, and every good has a positive value for the top type, $v(\{j\}, \overline t) > 0$. If the ratios $\varphi(\{j\}, \overline t)/\varphi(\{j\}, \underline t)$ are strictly ordered, $\frac{\varphi(b_{j_1},\overline t)}{\varphi(b_{j_1},\underline t)} < \dots < \frac{\varphi(b_{j_n},\overline t)}{\varphi(b_{j_n},\underline t)}$ with $\{b_{j_1},\dots,b_{j_n}\} = \{\{1\},\dots,\{n\}\}$, then the minimal optimal menu is a nested menu; in particular it is $\{\emptyset, b_{j_1}, b_{j_1} \cup b_{j_2}, \dots, \bigcup_{i=1}^{n-1} b_{j_i}, b^*\}$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: "the minimal optimal menu" is X → a minimal optimal menu of (MP) exists and every minimal optimal menu of (MP) is (has) X; reason: the paper's uniqueness claim made explicit
--   - correction: no sign condition on the singletons' top-type values → hypothesis v({j}, t̄) > 0 for every good j; reason: the printed theorem is false without it: n = 1, T = [0, 1], uniform F, v({1}, ·) ≡ −1 satisfies every printed hypothesis, but {∅} is the unique minimal optimal menu, not {∅, {1}}. The proof uses ϕ({j}, t̄) ≥ 0 and p. 16 states ϕ(b, t̄) = v(b, t̄) > 0 for b ≠ ∅; with v({j}, t̄) = 0 the menu still drops {j}. See DISPROOF.md
--   - reading: {∅, {b_j1}, ⋃_{i=1}^2 {b_ji}, …, ⋃_{i=1}^{n−1} {b_ji}, b*} → the prefixes {σ 0, …, σ (k − 1)}, k = 0, …, n, of the labelling σ (j_{k+1} = σ k); reason: the extra braces around singletons are notation (footnote 16: b* = ⋃ b_ji)
--   - encoding: labelling j_1, …, j_n with strictly ordered ratios → σ : Fin n ≃ Fin n with k ↦ ϕ({σ k}, t̄)/ϕ({σ k}, t̲) strictly increasing; reason: the same ordering; the denominators are negative by (S2)
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 5, p. 21, PDF p. 23

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree
import Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications

namespace ConstructiveBundling

/-- **Theorem 5** (arXiv:2502.07863v4, Theorem 5, p. 21; corrected). Suppose Assumptions 1 and 2 hold and
the consumer's valuation is additive. If the ratios `ϕ({j}, t̄)/ϕ({j}, t̲)` of the singletons are
strictly ordered, `ϕ(b_{j₁}, t̄)/ϕ(b_{j₁}, t̲) < ⋯ < ϕ(b_{j_n}, t̄)/ϕ(b_{j_n}, t̲)` with
`{b_{j₁}, …, b_{j_n}} = {{1}, …, {n}}`, then the minimal optimal menu is a nested menu; in particular
it is `{∅, b_{j₁}, b_{j₁} ∪ b_{j₂}, …, ⋃_{i<n} b_{jᵢ}, b*}`.

**Formalization Note** The labelling `j₁, …, j_n` is a permutation `σ` of the goods (`j_{k+1} = σ k`);
the menu is the set of the prefixes `{σ 0, …, σ (k − 1)}`, `k = 0, …, n` (`k = 0` gives `∅`,
`k = n` gives `b*`). Correction: every good has a positive value for the top type,
`v({j}, t̄) > 0` (the positivity `ϕ(b, t̄) = v(b, t̄) > 0` the paper states on p. 16); without it the
statement fails (n = 1, `v({1}, ·) ≡ −1`: the minimal optimal menu is `{∅}`). The standing
assumptions of Section 2 are in force. -/
theorem theorem_5 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (hadd : IsAdditive tlo thi v) (hpos : ∀ j : Fin n, 0 < v {j} thi)
    (σ : Fin n ≃ Fin n)
    (hσ : StrictMono fun k : Fin n => virtualValue tlo thi f v {σ k} thi / virtualValue tlo thi f v {σ k} tlo) :
    (∃ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M) ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M →
        IsNestedMenu M ∧
          M = (Finset.range (n + 1)).image
            (fun k => Finset.univ.filter fun j : Fin n => ((σ.symm j : Fin n) : ℕ) < k) := by sorry

end ConstructiveBundling
