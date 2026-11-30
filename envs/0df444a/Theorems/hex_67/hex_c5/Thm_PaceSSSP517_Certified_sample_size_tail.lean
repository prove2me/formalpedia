-- Prove2me | Theorems.hex_67.hex_c5.Thm_PaceSSSP517_Certified_sample_size_tail
-- name    : PaceSSSP517.Certified.sample_size_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:26.25292+00:00
-- url     : https://prove2.me/theorems/67c5c35f-9b39-5002-8921-92d0d8820015
-- title:
--   Sample size tail bound
-- statement:
--   Chernoff bound for the size of an independent edge sample.
--
--   Let $l$ be a duplicate-free list of edges and sample $F$ by including each listed edge independently with probability $p_e$. If $s\ge0$ and $\sum_{e\in l}p_e\le s$, then
--   $$\Pr\big[|F|>2s\big]\le e^{-s/3}.$$
--
--   This is the Chernoff bound for a sum of independent indicators with mean at most $s$ used in the proof of Theorem 3.6 to control the transient sample.
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 6 (space paragraph) and p. 18, Appendix A.5 (Chernoff bound $\Pr[|F_r|>2s]\le e^{-s/3}$)

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem sample_size_tail {n : ℕ} (p : Edge n → ℝ≥0) (hp : ∀ e, p e ≤ 1) (l : List (Edge n))
    (hl : l.Nodup) (s : ℝ) (hs : 0 ≤ s) (hsum : ∑ e ∈ l.toFinset, (p e : ℝ) ≤ s) :
    probability (sampleEdges p hp l) {F | 2 * s < (F.card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-s / 3)) := by sorry

end PaceSSSP517.Certified
