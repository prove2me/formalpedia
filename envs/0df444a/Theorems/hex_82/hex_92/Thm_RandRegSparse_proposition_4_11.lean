-- Prove2me | Theorems.hex_82.hex_92.Thm_RandRegSparse_proposition_4_11
-- name    : RandRegSparse.proposition_4_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:44:30.31218+00:00
-- url     : https://prove2.me/theorems/8292edad-bb7b-599d-98fc-afedf3eb1c78
-- title:
--   Proposition 4.11 — $L(G,D)/(np)\to F^*_{d,p}$ in probability and in $L^1$ for constant $d$
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$, and a constant degree $d$. For $G\sim G(n,d)$ and an independent $D\sim\mathcal D_p$,
--   $$\frac{L(G,D)}{np}\xrightarrow{P}F^*_{d,p}\quad(n\to\infty,\ nd\text{ even}),$$
--   that is, for all $\eta,\theta>0$, eventually $P_{G,D}\{|L(G,D)/(np)-F^*_{d,p}|>\eta\}\le\theta$. Here $F^*_{d,p}=q^d(1+o_d(1))$, meaning $F^*_{d',p}/q^{d'}\to1$ as $d'\to\infty$. Moreover, the convergence holds in $L^1$: $\lim_{n\to\infty}E_{G,D}[|L(G,D)/(np)-F^*_{d,p}|]=0$.
--
--   Differences from the source:
--   - encoding: convergence in probability and in L¹ as n → ∞ → ε–N statements under the joint law of (G, D), along nd even; reason: definitions; G(n,d) needs nd even
--   - reading: F*_{d,p} = q^d(1 + o_d(1)) → F*_{d′,p}/q^{d′} → 1 as d′ → ∞; reason: meaning of o_d(1)
--   - encoding: configuration-model multigraph G → its simple graph AFIsingKS.toGraph M; reason: self-loops and multi-edges do not affect matchings (p. 16)
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Proposition 4.11, p. 22

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport
import Definitions.hex_70.hex_93.Def_RandRegSparse_Fdp

namespace RandRegSparse

open Filter Topology

/-- **Proposition 4.11** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse
Network Designs, arXiv:2606.14995v2, Proposition 4.11, p. 22). For `G ∼ G(n, d)` with constant
degree `d`, `L(G, D)/(np) → F*_{d,p}` in probability, where `F*_{d,p} = q^d(1 + o_d(1))`; the
convergence also holds in `L¹`: `lim_{n→∞} E[|L(G, D)/(np) − F*_{d,p}|] = 0`.

**Formalization Note.** `L(G, D) = matchLoss (toGraph M) (supp D)`; probability and expectation are
over the joint law of `(G, D)` (`cmJointProb`, `cmJointE`), `n → ∞` along `nd` even. Convergence in
probability: `∀ η, θ > 0, ∃ N, ∀ n ≥ N, P{|L/(np) − F*| > η} ≤ θ`. The clause
`F* = q^d(1 + o_d(1))` is `F*_{d',p}/q^{d'} → 1` as `d' → ∞`. -/
theorem proposition_4_11 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) :
    (∀ η : ℝ, 0 < η → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
      cmJointProb n d p (fun M S =>
        η < |matchLoss (AFIsingKS.toGraph M) S / (n * p) - FdpStar d p|) ≤ θ) ∧
    Tendsto (fun d' : ℕ => FdpStar d' p / (1 - p) ^ d') atTop (𝓝 1) ∧
    (∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
      cmJointE n d p (fun M S =>
        |matchLoss (AFIsingKS.toGraph M) S / (n * p) - FdpStar d p|) ≤ θ) := by sorry

end RandRegSparse
