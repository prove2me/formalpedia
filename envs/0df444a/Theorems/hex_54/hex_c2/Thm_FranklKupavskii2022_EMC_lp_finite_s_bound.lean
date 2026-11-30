-- Prove2me | Theorems.hex_54.hex_c2.Thm_FranklKupavskii2022_EMC_lp_finite_s_bound
-- name    : FranklKupavskii2022.EMC.lp_finite_s_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:10.017286+00:00
-- url     : https://prove2.me/theorems/54c252c4-b7a7-5b54-912b-68586fe902ee
-- title:
--   Finite-$s$ form of the layer dual bound
-- statement:
--   There is $s_0$ such that for all $s\ge s_0$, all $K\ge2$ and all integers $m$ with
--   $$1.666\,sK-1\le m\le\tfrac53\,sK$$
--   we have
--   $$\frac34\,s\Bigl(\binom mK-\binom{m-s}K\Bigr)+\sum_{i=4}^{K}\frac{i-3}{4i}\,U_i\;\le\;s\binom mK\,B(K),$$
--   where $U_i=\binom{i(s+1)-1}{i+1}\binom{m+1-(i+1)(s+1)}{K-i}$ is the layer count of (51) for $(K+1)$-uniform families and $B(K)$ is the explicit dual bound of the layer linear program (platform definition `lpBound`).
--
--   This removes the dependence on $s$: it compares $1-\binom{m-s}K/\binom mK$ with $1-(1-\frac1{c_1K})^K$ and each normalized layer count $U_i/(s\binom mK)$ with its large-$s$ value, perturbed by the factors $\rho^{i+1}$ and $c_1<c_2$ built into $B(K)$ (compare (52)–(53) of the paper).
--
--   **Formalization Note.** $U_i$ is `layerBound m s (K+1) i`; the constants are $c_1=4997/3000$, $c_2=5/3$, $\rho=2001/2000$.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Appendix §10.1 (eqs. (51)–(53)) and §10.2 (bound on λ, p. 24)

import Mathlib
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP

namespace FranklKupavskii2022.EMC

theorem lp_finite_s_bound :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ K : ℕ, 2 ≤ K → ∀ m : ℕ,
      (1666 / 1000 : ℝ) * s * K - 1 ≤ m → (m : ℝ) ≤ 5 / 3 * s * K →
      3 / 4 * s * ((m.choose K : ℝ) - ((m - s).choose K : ℝ)) +
          ∑ i ∈ Finset.Icc 4 K, ((i : ℝ) - 3) / (4 * i) * (layerBound m s (K + 1) i : ℝ) ≤
        s * (m.choose K : ℝ) * lpBound K := by sorry

end FranklKupavskii2022.EMC
