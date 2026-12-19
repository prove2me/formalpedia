-- Prove2me | Theorems.hex_d5.hex_2d.Thm_ConstructiveBundling_theorem_8
-- name    : ConstructiveBundling.theorem_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:35:30.57577+00:00
-- url     : https://prove2.me/theorems/d52daa27-7a5d-5239-bf35-bff4ea59c9c9
-- title:
--   Theorem 8 — nested bundling under the union quantity condition
-- statement:
--   Suppose Assumptions 1, 2 and $v(b', \overline t) \ge v(b, \overline t)$ for all $b \subseteq b'$ hold. If (5.2) holds, then the minimal optimal menu is nested. In addition, $\{\emptyset, b^\star_1, b^\star_1 \cup b^\star_2, \dots, b^*\}$ is an optimal menu, where $b^\star_1, \dots, b^\star_{2^n}$ enumerate $B$ with $Q(b^\star_i) \ge Q(b^\star_j)$ for $i \le j$. The standing assumptions of Section 2 (density, $C^1$ values with $v(\emptyset,\cdot)=0$, (S1), (S2)) are in force.
--
--   Differences from the source:
--   - encoding: standing assumptions of Section 2, stated once on pp. 5–6 → explicit hypothesis Standing (continuous positive density on T with t̲ < t̄, C¹ values with v(∅, ·) = 0, (S1), (S2)); reason: the paper's standing assumptions made explicit; same instances
--   - encoding: v_t(b, t) = ∂v(b, t)/∂t in ϕ → derivWithin (v b) (Icc t̲ t̄) t; reason: v(b, ·) is C¹ on T; one-sided at the endpoints and the ordinary derivative inside, so the same ϕ
--   - encoding: goods {1,…,n}, bundles 2^{1,…,n}, lotteries ∆(B) → Fin n, Finset (Fin n), weight vectors in stdSimplex ℝ (Finset (Fin n)), point masses for deterministic bundles; reason: the same objects
--   - encoding: measurable mechanisms (a, p) : T → ∆(B) × ℝ → measurable a, p on ℝ with a(t) ∈ ∆(B) for t ∈ T; reason: values outside T play no role; every mechanism on T extends
--   - reading: Definition 5: Q(b) = 1 − F(t_b) with ϕ(b, t_b) = 0 → Q with Q(b) = 1 − F(t_b) for every non-empty b, where t_b is the unique zero of ϕ(b, ·) in T; Q(∅) unconstrained; reason: the definition presupposes that t_b exists and is unique (p. 16, uniqueness under strict single-crossing); Q(∅) is undefined since ϕ(∅, ·) ≡ 0
--   - reading: "the minimal optimal menu" is X → a minimal optimal menu of (MP) exists and every minimal optimal menu of (MP) is (has) X; reason: the paper's uniqueness claim made explicit
--   - encoding: enumeration {b⋆_1, …, b⋆_{2^n}} = B and the menu {∅, b⋆_1, b⋆_1 ∪ b⋆_2, …, b*} → e : Fin |B| ≃ B with Q ∘ e antitone; the menu {∅} ∪ {e 0 ∪ ⋯ ∪ e k}; reason: 0-based enumeration; ∅ may sit anywhere (Q(∅) is arbitrary), which does not change any union
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Theorem 8, p. 23, PDF p. 25

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree
import Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications

namespace ConstructiveBundling

/-- **Theorem 8** (arXiv:2502.07863v4, Theorem 8, p. 23). Suppose Assumptions 1, 2, and the assumption that
for any `b ⊆ b′`, `v(b′, t̄) ≥ v(b, t̄)` hold. If (5.2) holds, then the minimal optimal menu is nested. In
addition, `{∅, b⋆₁, b⋆₁ ∪ b⋆₂, …, b*}` is an optimal menu, in which `{b⋆₁, …, b⋆_{2^n}} = B` and the `b⋆ᵢ`
are ordered by the sold-alone quantity: for any `i ≤ j`, `Q(b⋆ᵢ) ≥ Q(b⋆_j)`.

**Formalization Note** The enumeration `b⋆` is a bijection `e : Fin |B| ≃ B` (`|B| = 2^n`), and the menu
is `{∅} ∪ {e 0 ∪ ⋯ ∪ e k : k}`. `Q(∅)` is unconstrained (the paper leaves it undefined); since adding
`∅` to a union changes nothing, the menu is the same wherever `∅` sits in the enumeration. "The minimal
optimal menu is nested": a minimal optimal menu of (MP) exists and every one is nested. The standing
assumptions of Section 2 are in force. -/
theorem theorem_8 {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (hv : ∀ b b' : Bundle n, b ⊆ b' → v b thi ≤ v b' thi)
    (Q : Bundle n → ℝ) (hQ : IsSoldAloneQuantity tlo thi f v Q) (hU : UnionQuantityCondition Q) :
    ((∃ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M) ∧ ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M → IsNestedMenu M) ∧
      ∀ e : Fin (Fintype.card (Bundle n)) ≃ Bundle n, (∀ i j, i ≤ j → Q (e j) ≤ Q (e i)) →
        IsOptimalMenuMP tlo thi f v
          (insert ∅ (Finset.univ.image fun k => (Finset.univ.filter fun i => i ≤ k).biUnion e)) := by sorry

end ConstructiveBundling
