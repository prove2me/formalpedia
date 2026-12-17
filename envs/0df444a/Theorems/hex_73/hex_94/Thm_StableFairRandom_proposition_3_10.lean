-- Prove2me | Theorems.hex_73.hex_94.Thm_StableFairRandom_proposition_3_10
-- name    : StableFairRandom.proposition_3_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:00.999168+00:00
-- url     : https://prove2.me/theorems/73942f9e-3336-5004-a473-12b2e22ef2f0
-- title:
--   Proposition 3.10 — every feasible fractional allocation has a utility-preserving implementing lottery
-- statement:
--   Let $(I,J,(v_k))$ be a market satisfying the standing assumptions ($q\in\mathbb Z_{++}$, $\mathrm{dom}(v_k)\subseteq\{0,\dots,q\}^{A_k}$, $v_k(0)=0$, every $v_k$ M♮-concave). For every feasible fractional allocation $\pi\in\mathbb R^A_+$, there exists a lottery allocation $\lambda\in\Delta(M)$ that induces $\pi$ and simultaneously delivers to each agent the utility assigned to her fractional bundle: $\sum_{x\in M}\lambda_x v_k(x_k)=\bar v_k(\pi_k)$ for all $k\in I\cup J$.
--
--   Differences from the source:
--   - encoding: lottery $\lambda\in\Delta(M)$ and $\sum_x\lambda_x v_k(x_k)$ → finitely supported `lam : (I → J → ℤ) →₀ ℝ`, nonnegative with total weight 1 and support in the feasible allocations; expected utility in `EReal`; reason: Lean convention; every distribution on the finite set $M$ is such a function and conversely
--   - encoding: bundle $x_k = x|_{A_k}$ with $A_i=\{i\}\times J$, $A_j=I\times\{j\}$ → worker bundle = row `x i : J → ℤ`, firm bundle = column `col x j : I → ℤ`; reason: the paper identifies $A_k$ with $k$'s potential partners (p. 5); same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Proposition 3.10, p. 13

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market

namespace StableFairRandom

/-- **Proposition 3.10** (Imamura and Kawase, arXiv:2606.18574v2, Proposition 3.10, p. 13).
In a market satisfying the standing assumptions (`q ≥ 1`, `dom(v_k) ⊆ {0,…,q}^{A_k}`,
`v_k(0) = 0`, every `v_k` M♮-concave), for every feasible fractional allocation `π ∈ ℝ^A_+`
there is a lottery allocation `λ ∈ Δ(M)` that induces `π` and simultaneously delivers to each
agent the utility assigned to her fractional bundle: `Σ_{x ∈ M} λ_x v_k(x_k) = v̄_k(π_k)` for
every `k ∈ I ∪ J`.

**Formalization Note.** `λ` is a finitely supported probability distribution on feasible
deterministic allocations (`M.IsLottery`); expected utilities are computed in `EReal` and are
finite because the support is feasible. -/
theorem proposition_3_10 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) (π : I → J → ℝ)
    (hπ : M.IsFeasibleFrac π) :
    ∃ lam, M.IsLottery lam ∧ Induces lam π ∧ M.UtilityPreserving lam π := by sorry

end StableFairRandom
