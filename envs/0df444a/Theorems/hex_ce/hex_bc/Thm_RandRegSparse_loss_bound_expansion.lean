-- Prove2me | Theorems.hex_ce.hex_bc.Thm_RandRegSparse_loss_bound_expansion
-- name    : RandRegSparse.loss_bound_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:38:06.258244+00:00
-- url     : https://prove2.me/theorems/cebce7e7-b118-5fd8-9f65-52c70c33672f
-- title:
--   Deterministic matching-loss bound for an expanding regular multigraph
-- statement:
--   Let $M$ be a perfect matching of the $nd$ half-edges of $n$ vertices with $d$ half-edges each (a $d$-regular multigraph in the configuration model), and let $G$ be the simple graph on $[n]$ in which $u \ne v$ are adjacent when some half-edge of $u$ is paired with a half-edge of $v$. For vertex sets $X, Y$ write $e_M(X,Y)$ for the number of half-edges at $X$ paired with a half-edge at $Y$. Let $p \in [0,1]$, $q = 1-p$, and let $L(G) = \mathbb E_S\big[2(\mu(K_n[S]) - \mu(G[S]))\big]$ be the expected matching loss when every vertex is kept independently with probability $p$.
--
--   Suppose $d \ge 3$, $K_0 \ge 2$, $\beta \ge 1$, $3(\beta+1) \le 2d$, $\lambda(\beta+1) \le d$, $(\beta+1)\cdot 2K \le z_2$, and $0 \le r \le 1$ with $q = r^3$. Put $t = 1/(d+1)$ and $W = 2/(t(1-t)^d)$, and assume
--   $$
--   W^2 r^{2d-6} \le 1, \qquad W^2 q^{\beta-1} \le \tfrac12 .
--   $$
--   Assume also that $M$ satisfies:
--
--   1. (no big cut) $e_M(X,Y) \ne 0$ for all disjoint $X, Y$ with $|X|, |Y| \ge K$;
--   2. (small sets are sparse) $e_M(Z,Z) \le 3|Z| + 1$ whenever $|Z| \le z_1$;
--   3. (medium sets are sparse) $e_M(Z,Z) < 2\lambda |Z|$ whenever $z_1 < |Z| \le z_2$.
--
--   Let $\mathrm{cyc}$ be the number of vertex sets $C$ with $1 \le |C| \le K_0$ and $e_M(C,C) \ge 2|C|$. Then
--   $$
--   L(G) \le n p q^d + 5\,\mathrm{cyc} + n\Big(W^3 r^{4d-12} + 2^{-\lfloor z_1/(d+1) \rfloor}\Big) + \Big\lfloor \frac{n}{K_0} \Big\rfloor .
--   $$
--
--   The term $n p q^d$ counts surviving vertices all of whose neighbours were deleted (these are unavoidable losses), and the remaining terms are lower order once $d$ is large and the expansion properties hold. Together with high-probability estimates for properties 1-3 and for $\mathrm{cyc}$, it gives the fractional-loss bound of Theorem 4.3(a).
--
--   **Formalization Note** $M$ is `AFIsingKS.Matching n d`, $G$ is `AFIsingKS.toGraph M`, $e_M$ is `RandRegSparse.cmEdgeCount`, and $L(G)$ is `SparseMatchingDesign.matchingLoss p ⊤ G`. Natural-number subtraction and division are truncated.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs (EC 2026), arXiv:2606.14995v2, https://arxiv.org/abs/2606.14995, Theorem 4.3(a), p. 16. Deterministic step of a direct proof of Theorem 4.3(a) (an alternative to the local-weak-convergence route of Section 4.3 and Appendix B.3), built on the Tutte-Berge formula (Lemma 4.5, p. 18) and the no-big-cut property (Lemma B.2, p. 40).

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **Deterministic matching-loss bound for an expanding configuration** (the deterministic step
of the proof of Theorem 4.3(a) of Li, Niu, Wei and Xu, arXiv:2606.14995v2). If the multigraph `M`
has no big cut at scale `K`, its small sets are sparse (at most `3|Z| + 1` half-edge pairs for
`|Z| ≤ z₁`, fewer than `2λ|Z|` for `z₁ < |Z| ≤ z₂`), then `L(G) = E_S[L(G, S)]` is at most
`n p q^d + 5 cyc + n (W³ r^{4d-12} + 2^{-⌊z₁/(d+1)⌋}) + ⌊n / K₀⌋`, where `q = 1 - p = r³`,
`W = 2 / (t (1-t)^d)` with `t = 1/(d+1)`, and `cyc` is the number of vertex sets `C` with
`1 ≤ |C| ≤ K₀` spanning at least `|C|` edges. -/
theorem loss_bound_expansion {n d : ℕ} (M : AFIsingKS.Matching n d) (p r : ℝ)
    (K z₁ z₂ lam β K₀ : ℕ)
    (hcut : ∀ X Y : Finset (Fin n), Disjoint X Y → K ≤ X.card → K ≤ Y.card →
      cmEdgeCount M X Y ≠ 0)
    (hden1 : ∀ Z : Finset (Fin n), Z.card ≤ z₁ → cmEdgeCount M Z Z ≤ 3 * Z.card + 1)
    (hden2 : ∀ Z : Finset (Fin n), z₁ < Z.card → Z.card ≤ z₂ →
      cmEdgeCount M Z Z < 2 * lam * Z.card)
    (hz : (β + 1) * (2 * K) ≤ z₂) (hlam : lam * (β + 1) ≤ d) (hβd : 3 * (β + 1) ≤ 2 * d)
    (hβ : 1 ≤ β) (hd : 3 ≤ d) (hK₀ : 2 ≤ K₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 1 - p = r ^ 3)
    (hb1 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * r ^ (2 * d - 6) ≤ 1)
    (hb2 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * (1 - p) ^ (β - 1) ≤
      1 / 2) :
    SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤
      n * (p * (1 - p) ^ d) +
        5 * ((Finset.univ.filter (fun C : Finset (Fin n) =>
          1 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C)).card : ℝ) +
        n * ((2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 3 * r ^ (4 * d - 12) +
          (1 / 2) ^ (z₁ / (d + 1))) + ((n / K₀ : ℕ) : ℝ) := by sorry

end RandRegSparse
