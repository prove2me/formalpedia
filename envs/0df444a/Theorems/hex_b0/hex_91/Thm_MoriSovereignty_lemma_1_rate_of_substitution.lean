-- Prove2me | Theorems.hex_b0.hex_91.Thm_MoriSovereignty_lemma_1_rate_of_substitution
-- name    : MoriSovereignty.lemma_1_rate_of_substitution
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:47.417537+00:00
-- url     : https://prove2.me/theorems/b091d948-7945-5841-8de1-70b10b6e36eb
-- title:
--   Lemma 1 — $\mu^{\succsim}_{j,k} = \frac{u(x_j,y_k,\cdot)-u(y_j,y_k,\cdot)}{u(y_j,x_k,\cdot)-u(y_j,y_k,\cdot)} = \frac{w_j\Delta u_{j,j}}{w_k\Delta u_{k,k}}$ at every $x_{-jk}$
-- statement:
--   Let $j \ne k$, $x_j, y_j \in X_j$, $x_k, y_k \in X_k$, and let $\succsim \in \mathcal R$ be represented by $u(x) = \sum_\ell w_\ell u_{\ell,\ell}(x_\ell)$ with every $w_\ell > 0$, $u_{j,j}(x_j) > u_{j,j}(y_j)$ and $u_{k,k}(x_k) > u_{k,k}(y_k)$. Then for any $x_{-jk}$ there are $\alpha, \beta \in (0,1)$ as in the definition of $\mu^{\succsim}_{j,k}$, and for every such pair
--   $$\frac{\alpha}{\beta} = \frac{u(x_j,y_k,x_{-jk}) - u(y_j,y_k,x_{-jk})}{u(y_j,x_k,x_{-jk}) - u(y_j,y_k,x_{-jk})} = \frac{w_j\,(u_{j,j}(x_j) - u_{j,j}(y_j))}{w_k\,(u_{k,k}(x_k) - u_{k,k}(y_k))}, \qquad (1)$$
--   and the first equality also holds with $u$ replaced by any utility index that represents $\succsim$.
--
--   Differences from the source:
--   - encoding: I a set of n individuals, X = X_1 × ⋯ × X_n, X_{-i} = ∏_{j≠i} X_j, each X_i with at least two outcomes → a Fintype ι, X = ∀ i, X i, X_{-i} = ∀ j : {j // j ≠ i}, X j, [∀ i, Nontrivial (X i)]; reason: the same products and the standing assumption of p. 5
--   - encoding: lotteries Δ(X) (resp. Δ(Y)): probability distributions with finite support; ∫u dP the finite sum (footnote 2) → Lottery Ω: a PMF with finite support; Lottery.expect u P = Σ_{ω ∈ supp P} P(ω) u(ω); marginals are PMF pushforwards; reason: the same objects and the same expected utility
--   - reading: μ^≿_{j,k} = α/β with α, β ∈ (0,1) from two indifferences whose existence the definition asserts (PDF p. 25) → the statement asserts existence of such α, β and that every such pair satisfies (1); reason: μ is well defined exactly when such weights exist and their ratio is unique; this is how the definition is used
--   - encoding: x_{-jk} and the outcomes (x_j, y_k, x_{-jk}) etc. → an outcome z with coordinates j, k overwritten (update2 z j a k b); reason: every x_{-jk} arises from some z and conversely
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, Lemma 1, p. 25

import Mathlib
import Definitions.hex_cd.hex_ef.Def_MoriSovereignty_SWF

namespace MoriSovereignty

/-- **Lemma 1** (arXiv:2606.25904v2, Lemma 1, p. 25). Consider any distinct `j, k ∈ I`,
`x_j, y_j ∈ X_j` and `x_k, y_k ∈ X_k`. Suppose that `≿ ∈ R` is represented by
`u(x) = Σ_ℓ w_ℓ u_{ℓ,ℓ}(x_ℓ)`, where each `w_ℓ > 0`, `u_{j,j}(x_j) > u_{j,j}(y_j)` and
`u_{k,k}(x_k) > u_{k,k}(y_k)`. Then for any `x_{-jk}`,
`μ^≿_{j,k}((x_j, y_j), (x_k, y_k))
   = [u(x_j, y_k, x_{-jk}) − u(y_j, y_k, x_{-jk})] / [u(y_j, x_k, x_{-jk}) − u(y_j, y_k, x_{-jk})]
   = w_j (u_{j,j}(x_j) − u_{j,j}(y_j)) / (w_k (u_{k,k}(x_k) − u_{k,k}(y_k)))`. (1)
The first equality also holds with `u` replaced by any utility index that represents `≿`.

**Formalization Note** `μ = α / β` for the weights `α, β ∈ (0, 1)` of the definition on pp. 24–25
(`IsRateWeights`); the statement asserts that such weights exist, as the definition does, and that
every such pair satisfies (1), so `μ` is well defined. `x_{-jk}` is carried by `z`. Display (1) is
read from the page image: the text layer drops `w_j` and `w_k`. -/
theorem lemma_1_rate_of_substitution {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Nontrivial (X i)]
    (r : Pref (∀ i, X i)) (v : ∀ ℓ, X ℓ → ℝ) (w : ι → ℝ) (hw : ∀ ℓ, 0 < w ℓ)
    (hrep : IsVNMIndex r (fun x => ∑ ℓ, w ℓ * v ℓ (x ℓ)))
    (j k : ι) (hjk : j ≠ k) (xj yj : X j) (xk yk : X k)
    (hj : v j yj < v j xj) (hk : v k yk < v k xk) (z : ∀ i, X i) :
    let u : (∀ i, X i) → ℝ := fun x => ∑ ℓ, w ℓ * v ℓ (x ℓ)
    (∃ α β : unitInterval, IsRateWeights r j k xj yj xk yk z α β) ∧
      ∀ α β : unitInterval, IsRateWeights r j k xj yj xk yk z α β →
        ((α : ℝ) / β =
            (u (update2 z j xj k yk) - u (update2 z j yj k yk)) /
              (u (update2 z j yj k xk) - u (update2 z j yj k yk)) ∧
          (u (update2 z j xj k yk) - u (update2 z j yj k yk)) /
              (u (update2 z j yj k xk) - u (update2 z j yj k yk)) =
            w j * (v j xj - v j yj) / (w k * (v k xk - v k yk)) ∧
          ∀ u' : (∀ i, X i) → ℝ, Represents r u' →
            (α : ℝ) / β =
              (u' (update2 z j xj k yk) - u' (update2 z j yj k yk)) /
                (u' (update2 z j yj k xk) - u' (update2 z j yj k yk))) := by sorry

end MoriSovereignty
