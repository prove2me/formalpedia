-- Prove2me | Theorems.hex_71.hex_85.Thm_RandRegSparse_theorem_3_4_transfer
-- name    : RandRegSparse.theorem_3_4_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:41:39.788286+00:00
-- url     : https://prove2.me/theorems/718506fd-da44-568b-bf6c-8beb83fb2810
-- title:
--   Reduction of Theorem 3.4 to the extreme point $D^\star(n)$: $P_G\{L_{\mathcal D}(G)\le 2a\}\ge 1-n\eta/a$
-- statement:
--   Fix $p\in(0,1)$, integers $n,d\ge0$, a threshold $a>0$ and a number $\eta$. Let $G\sim\mathcal G(n,n,d)$ be the random $d$-regular bipartite configuration-model graph, let $D^\star(n)$ be the canonical extreme point (3.11) of the slice of total demand $n$ (the first $\lfloor np\rfloor$ coordinates equal $1/p$, the next one carries the remainder), and suppose
--
--   $$P_G\bigl\{L(G,D^\star(n))>a\bigr\}\le\eta .$$
--
--   Then for every $(1/p)$-bounded demand distribution $\mathcal D\in\mathcal B(p)$,
--
--   $$P_G\bigl\{L_{\mathcal D}(G)\le 2a\bigr\}\ge 1-\frac{n\eta}{a}.$$
--
--   This is the second stage of the proof of Theorem 3.4: it transfers a high-probability loss bound at the single Bernoulli-type demand vector $D^\star(n)$ to a high-probability bound on the expected loss under an arbitrary, possibly correlated, demand distribution supported on $[0,1/p]^n$. The ingredients are the convexity reduction (Lemma 3.7), demand monotonicity (Lemma 3.8), the comparison $L(G,D^\star(t))\le L(G,D^\star(n))$ for all $t\in[0,n/p]$, and Markov's inequality applied to the excess loss $\mathbb E_D[(L(G,D)-a)^+]$.
--
--   **Formalization Note** $L_{\mathcal D}(G)$ is `expectedFlexLoss σ.Adj μ`, a Bochner integral; $P_G$ is `bcmProb` over the $(nd)!$ half-edge bijections.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Section 3.4, proof of Theorem 3.4, eqs. (3.13)–(3.14), pp. 14–15

import Mathlib
import Definitions.hex_23.hex_73.Def_RandRegSparse_ExcessLoss
open MeasureTheory

namespace RandRegSparse

theorem theorem_3_4_transfer (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (n d : ℕ) (a η : ℝ) (ha : 0 < a)
    (hη : bcmProb (fun σ : BiConfig n d => a < flexLoss σ.Adj (dStar n p n)) ≤ η)
    (μ : Measure (Fin n → ℝ)) (hμ : IsBoundedDemand p μ) :
    1 - n * η / a ≤ bcmProb (fun σ : BiConfig n d => expectedFlexLoss σ.Adj μ ≤ 2 * a) := by sorry

end RandRegSparse
