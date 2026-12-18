-- Prove2me | Theorems.hex_6d.hex_a2.Thm_ExplainInfoDesign_lemma_4_4
-- name    : ExplainInfoDesign.lemma_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:05.329528+00:00
-- url     : https://prove2.me/theorems/6da2c617-cc9d-51fc-9eca-70de89b8aaed
-- title:
--   Lemma 4.4 — in the Section 4.1.2 instance the optimal (m+1)-signaling scheme has utility 1
-- statement:
--   **Lemma 4.4.** In the instance of Section 4.1.2 ($m\ge1$, $0<\varepsilon<\frac1{m+1}$, affinely independent $x_1,\dots,x_{m+1}\in[0,1]^m$, $x_0$ their average, masses $\frac1{m+1}-\varepsilon$ at each $x_i$ and $(m+1)\varepsilon$ at $x_0$, $u=1$ exactly at the $\mu_i$), the optimal $(K=m+1)$-signaling scheme $\pi^*$ achieves expected utility $U(\pi^*)=1$: some $(m+1)$-signaling scheme attains $1$, and $\mathrm{OPT}_{\mathcal I}(m+1)=1$.
--
--   Differences from the source:
--   - encoding: information policy (S, π) with |S| ≤ K → Scheme on the signal type Fin K; reason: any finite S with |S| ≤ K embeds into Fin K; unused signals are sent with probability 0
--   - encoding: x_1, …, x_{m+1} and the masses of Section 4.1.2 → points indexed by Fin (m+1); the prior Σ_i (1/(m+1) − ε) δ_{x_i} + (m+1)ε δ_{x_0}; reason: 0-based indexing; the same instance
--   - encoding: the optimal (m+1)-signaling scheme achieves U(π*) = 1 → some (m+1)-signaling scheme has U = 1, and OPT_I(m+1) = 1; reason: the optimum is attained and equals 1
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 4.4, p. 19 (PDF 20); proof in Appendix C.3

import Mathlib
import Definitions.hex_26.hex_fc.Def_ExplainInfoDesign_OptSignaling
import Definitions.hex_30.hex_a4.Def_ExplainInfoDesign_TightInstance
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 4.4** (arXiv:2508.14196v4, p. 19; proof in Appendix C.3). In the instance of
Section 4.1.2 (`m ≥ 1`, `0 < ε < 1/(m+1)`, affinely independent `x_1, …, x_{m+1} ∈ [0, 1]^m`), the
optimal `(K = m + 1)`-signaling scheme `π*` achieves expected utility `U(π*) = 1`: some
`(m+1)`-signaling scheme attains `1`, and `OPT_I(m + 1) = 1`. -/
theorem lemma_4_4 (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 / ((m : ℝ) + 1)) (x : Fin (m + 1) → (Fin m → ℝ)) (hx : AffineIndependent ℝ x)
    (hxc : ∀ i, x i ∈ cube m) :
    (∃ π : Scheme (Fin m → ℝ) (m + 1), expUtil (tightPrior m ε x) (tightUtil m ε x) π = 1) ∧
      OPT (tightPrior m ε x) (tightUtil m ε x) (m + 1) = 1 := by sorry

end ExplainInfoDesign
