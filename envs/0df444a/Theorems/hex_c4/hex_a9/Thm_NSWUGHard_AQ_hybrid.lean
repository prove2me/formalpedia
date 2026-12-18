-- Prove2me | Theorems.hex_c4.hex_a9.Thm_NSWUGHard_AQ_hybrid
-- name    : NSWUGHard.AQ.hybrid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:15:12.757515+00:00
-- url     : https://prove2.me/theorems/c4a9d730-8bc4-59c4-b7d7-878ca03ceff6
-- title:
--   Lindeberg hybrid bound for $k$ pairwise independent copies
-- statement:
--   Let $q\ge0$, $k\ge2$, $R\ge0$, and let $\nu\ge0$ be a pairwise uniform function on $\{0,\dots,q\}^k$ (for all distinct coordinates $j_1\neq j_2$ and all $s,t$, the two-dimensional marginal satisfies $\sum_{w:\,w_{j_1}=s,\,w_{j_2}=t}\nu(w)=\frac1{(q+1)^2}$). Let $g:\{0,\dots,q\}^R\to[0,1]$. For each coordinate $i\in[R]$ write $g-E_ig=L_i+H_i$, where $E_ig$ averages $g$ over the $i$-th coordinate, and let $\ell_i,h_i,a_i\ge0$ satisfy
--
--   $$\mathbb E[L_i^4]\le\ell_i^4,\qquad\mathbb E[H_i^2]\le h_i^2,\qquad\mathbb E[(g-E_ig)^2]\le a_i^2$$
--
--   (uniform measure). Then
--
--   $$\Big|\mathbb E_{y\sim\nu^{\otimes R}}\Big[\prod_{j=1}^kg(y^j)\Big]-(\mathbb E g)^k\Big|\le 2^{k+1}\sum_{i=1}^R\big(\ell_i a_i\sqrt{a_i}+h_ia_i\big).$$
--
--   Replacing the column law by the uniform law one coordinate at a time, terms involving at most two copies do not change by pairwise independence; this is the invariance step of Theorem 2.6.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 2.6 (Mossel), p. 9; Mossel, GAFA 2010, Sec. 6

import Mathlib
import Definitions.hex_b9.hex_e8.Def_NSWUGHard_MS

noncomputable section
open Classical

namespace NSWUGHard.AQ

/-- Lindeberg hybrid bound on `[q]_0^R` with `k` correlated copies: replacing a pairwise uniform
column law `ν` by the uniform law changes `E[Π_j g(y^j)]` only through third-order terms. -/
theorem hybrid {q k R : ℕ} (hk : 2 ≤ k) (ν : (Fin k → Fin (q + 1)) → ℝ) (hν0 : ∀ w, 0 ≤ ν w)
    (hνp : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ s t : Fin (q + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin (q + 1) => w j₁ = s ∧ w j₂ = t), ν w =
        1 / ((q : ℝ) + 1) ^ 2)
    (g : Cube q R → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (Lf Hf : Fin R → Cube q R → ℝ) (hsplit : ∀ i y, g y - MS.avgAt i g y = Lf i y + Hf i y)
    (ℓ h a : Fin R → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (hh : ∀ i, 0 ≤ h i) (ha : ∀ i, 0 ≤ a i)
    (hL : ∀ i, cubeExp (q := q) (fun y => Lf i y ^ 4) ≤ ℓ i ^ 4)
    (hH : ∀ i, cubeExp (q := q) (fun y => Hf i y ^ 2) ≤ h i ^ 2)
    (hA : ∀ i, cubeExp (q := q) (fun y => (g y - MS.avgAt i g y) ^ 2) ≤ a i ^ 2) :
    |∑ W : Fin R → Fin k → Fin (q + 1), (∏ i : Fin R, ν (W i)) * ∏ j : Fin k, g (fun i => W i j) -
        cubeExp (q := q) g ^ k| ≤
      2 ^ (k + 1) * ∑ i : Fin R, (ℓ i * a i * Real.sqrt (a i) + h i * a i) := by sorry

end NSWUGHard.AQ
