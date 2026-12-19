-- Prove2me | Theorems.hex_d9.hex_12.Thm_ConstructiveBundling_theorem_3
-- name    : ConstructiveBundling.theorem_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-18T17:33:44.880487+00:00
-- url     : https://prove2.me/theorems/d91291df-7dc9-5a7f-8841-31514353c1dc
-- title:
--   Theorem 3 — tree bundling with every upgrade
-- statement:
--   Suppose conditions 1 and 2 of Proposition 5, Assumptions 1 and 2, and $v(b_1, \overline t) < v(b_2, \overline t)$ for all $b^{root} \subseteq b_1 \subsetneq b_2 \subseteq b^*$ hold. The minimal optimal menu is a tree menu if (1) there are at least two bundles $\tilde b$ with $b^{root} \subsetneq \tilde b \subsetneq b^*$, and (2) there is an increasing, strictly convex $\mathfrak f : [0,1] \to [0,1]$ with
--   $$\frac{\varphi(\tilde b,\underline t) - \varphi(b^{root},\underline t)}{\varphi(b^*,\underline t) - \varphi(b^{root},\underline t)} = \mathfrak f\Big(\frac{\varphi(\tilde b,\overline t) - \varphi(b^{root},\overline t)}{\varphi(b^*,\overline t) - \varphi(b^{root},\overline t)}\Big)$$
--   for every $\tilde b$ with $b^{root} \subsetneq \tilde b \subsetneq b^*$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: Definition 5: Q(b) = 1 − F(t_b) with ϕ(b, t_b) = 0 → Q with Q(b) = 1 − F(t_b) for every non-empty b, where t_b is the unique zero of ϕ(b, ·) in T; Q(∅) unconstrained; reason: the definition presupposes that t_b exists and is unique (p. 16, uniqueness under strict single-crossing); Q(∅) is undefined since ϕ(∅, ·) ≡ 0
--   - reading: {b^root} = argmax_b̃ Q(b̃) → b^root ≠ ∅ and Q(b) < Q(b^root) for every non-empty b ≠ b^root; reason: Q is defined on non-empty bundles only
--   - reading: "the minimal optimal menu" is X → a minimal optimal menu of (MP) exists and every minimal optimal menu of (MP) is (has) X; reason: the paper's uniqueness claim made explicit
--   - encoding: 𝔣 : [0, 1] → [0, 1] increasing and strictly convex → frak : ℝ → ℝ with MapsTo [0, 1] → [0, 1], MonotoneOn and StrictConvexOn on [0, 1]; reason: only the values on [0, 1] matter; the arguments lie in (0, 1) by the monotonicity assumption
--   - encoding: the ratio with denominator ϕ(b*, t̲) − ϕ(b^root, t̲) → condition (2) includes ϕ(b*, t̲) ≠ ϕ(b^root, t̲); reason: excludes only the case where the printed ratio is undefined (Lean would read x/0 = 0); the t̄-denominator is positive by the monotonicity assumption
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 3, p. 18, PDF p. 20

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree

namespace ConstructiveBundling

/-- **Theorem 3** (arXiv:2502.07863v4, Theorem 3, p. 18). Suppose conditions 1 and 2 of Proposition 5,
Assumptions 1 and 2, and the assumption that for any `b₁, b₂` with `b^root ⊆ b₁ ⊊ b₂ ⊆ b*`,
`v(b₁, t̄) < v(b₂, t̄)` hold, where `b*` is the grand bundle. The minimal optimal menu is a tree menu if
(1) `|{b̃ : b^root ⊊ b̃ ⊊ b*}| ≥ 2`, and (2) there exists `𝔣 : [0, 1] → [0, 1]` increasing and strictly
convex such that for any `b̃` with `b^root ⊊ b̃ ⊊ b*`,
`(ϕ(b̃, t̲) − ϕ(b^root, t̲)) / (ϕ(b*, t̲) − ϕ(b^root, t̲)) = 𝔣((ϕ(b̃, t̄) − ϕ(b^root, t̄)) / (ϕ(b*, t̄) − ϕ(b^root, t̄)))`.

**Formalization Note** `𝔣` (`frak`) is a function `ℝ → ℝ` mapping `[0, 1]` into `[0, 1]`, weakly
increasing and strictly convex on `[0, 1]`. Condition (2) includes `ϕ(b*, t̲) ≠ ϕ(b^root, t̲)`, without
which its left-hand ratio is undefined (the `t̄`-denominator is positive by the monotonicity
assumption). "The minimal optimal menu is a tree menu": a minimal optimal menu of (MP) exists and every
one is a tree menu. The standing assumptions of Section 2 are in force. -/
theorem theorem_3 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (Q : Bundle n → ℝ) (hQ : IsSoldAloneQuantity tlo thi f v Q) (broot : Bundle n) (hroot : RootConditions thi v Q broot)
    (hv : ∀ b1 b2 : Bundle n, broot ⊆ b1 → b1 ⊂ b2 → v b1 thi < v b2 thi)
    (hcard : 2 ≤ (Finset.univ.filter fun bt : Bundle n => broot ⊂ bt ∧ bt ⊂ Finset.univ).card)
    (hfrak : ∃ frak : ℝ → ℝ, Set.MapsTo frak (Set.Icc 0 1) (Set.Icc 0 1) ∧
      MonotoneOn frak (Set.Icc 0 1) ∧ StrictConvexOn ℝ (Set.Icc 0 1) frak ∧
      virtualValue tlo thi f v (Finset.univ : Bundle n) tlo ≠ virtualValue tlo thi f v broot tlo ∧
      ∀ bt : Bundle n, broot ⊂ bt → bt ⊂ Finset.univ →
        (virtualValue tlo thi f v bt tlo - virtualValue tlo thi f v broot tlo) /
            (virtualValue tlo thi f v (Finset.univ : Bundle n) tlo - virtualValue tlo thi f v broot tlo) =
          frak ((virtualValue tlo thi f v bt thi - virtualValue tlo thi f v broot thi) /
            (virtualValue tlo thi f v (Finset.univ : Bundle n) thi - virtualValue tlo thi f v broot thi))) :
    (∃ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M) ∧ ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M → IsTreeMenu M := by sorry

end ConstructiveBundling
