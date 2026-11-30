-- Prove2me | Theorems.hex_d2.hex_29.Thm_PaceSSSP517_Certified_size_round
-- name    : PaceSSSP517.Certified.size_round
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:25.040107+00:00
-- url     : https://prove2.me/theorems/d2293c7b-61e4-4aa9-b34a-42e58fc08346
-- title:
--   Per-round sample size event
-- statement:
--   The sample of any reachable round has at most $2s$ edges, except with probability $e^{-s/3}$.
--
--   Assume the standing parameters, a connected graph $G$ and a $(2k-1+\varepsilon)$-spanner $H$. Condition on any reachable history before Pass A of a round (a legal sample trace of non-stopping rounds). Then the fresh sample $F_r$ satisfies
--   $$\Pr\big[|F_r\cap E|>2s\big]\le e^{-s/3},\qquad s=(20/\varepsilon)kn^{1+1/k}\ln n .$$
--
--   Indeed $\mathbb E|F_r|=\sum_e p^{(r)}_e\le s_r\le s$ and the indicators are independent. This is the per-round space event of the proof of Theorem 3.6.
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 18, Appendix A.5 (definition of the event E)

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem size_round (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (a : State n) (ha : PreHistory G H s₀ k ε a) :
    probability (sampleLaw G a) {F | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-budget n k ε / 3)) := by sorry

end PaceSSSP517.Certified
