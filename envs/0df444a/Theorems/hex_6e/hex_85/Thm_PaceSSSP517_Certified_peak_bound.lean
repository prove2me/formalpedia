-- Prove2me | Theorems.hex_6e.hex_85.Thm_PaceSSSP517_Certified_peak_bound
-- name    : PaceSSSP517.Certified.peak_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:29.431074+00:00
-- url     : https://prove2.me/theorems/6e85bbed-91ec-49b8-9ad2-f5d4b191f41e
-- title:
--   Peak memory bound of PACE
-- statement:
--   Word accounting of the explicit memory layout (Theorem 3.6, space clause).
--
--   For every constant $C_H>0$ there are constants $C_1,C_2>0$ such that the following holds for all inputs. Assume the standing parameters, a spanner $H$ and a spanner workspace peak $P_0$ both at most $C_H\varepsilon^{-1}n^{1+1/k}\ln n$, and a list of $R$ round records with $1\le R\le R_{\mathrm{wc}}$, at most $Rs/2$ stored violators in total, and in each round a sample of at most $2s$ edges and a tree with at most $n-1$ edges. Then for every choice of stream orders the peak number of words of the implementation satisfies
--   $$\mathrm{peakWords}\le C_1\,(s+Rn+V_R)\qquad\text{and}\qquad \mathrm{peakWords}\le C_2\,\varepsilon^{-2}k^3n^{1+1/k}\ln n .$$
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 7, Theorem 3.6 (space); p. 6 (space paragraph); p. 18, Appendix A.5 'Resources'

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem peak_bound (C_H : ℝ) (hC : 0 < C_H) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n)) (P0 : ℕ)
        (ts : List (Round n)),
        Parameters n k ε →
        (H.card : ℝ) ≤ C_H * (ε⁻¹ * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n) →
        (P0 : ℝ) ≤ C_H * (ε⁻¹ * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n) →
        1 ≤ ts.length → ts.length ≤ roundCap k ε →
        (Vcount G ts : ℝ) ≤ ts.length * budget n k ε / 2 →
        (∀ t ∈ ts, (t.sample.card : ℝ) ≤ 2 * budget n k ε ∧ t.tree.card + 1 ≤ n) →
        ∀ orders : ℕ → List (Edge n),
          (peakWords G H k ε P0 orders ts : ℝ) ≤
              C₁ * (budget n k ε + ts.length * n + Vcount G ts) ∧
          (peakWords G H k ε P0 orders ts : ℝ) ≤
              C₂ * (ε⁻¹^2 * (k : ℝ)^3 * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n) := by sorry

end PaceSSSP517.Certified
