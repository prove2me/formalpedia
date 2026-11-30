-- Prove2me | Theorems.hex_c0.hex_4a.Thm_LinMatroidSecretary_Online_sel_formula
-- name    : LinMatroidSecretary.Online.sel_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:50.669685+00:00
-- url     : https://prove2.me/theorems/c04a9b70-fa5a-4ecb-8278-b1271f0687d8
-- title:
--   Algorithm 1 selects each OPT element with probability (1/n)Σ k/(i-1)
-- statement:
--   Let $F$ be a finite field, $1\le k<n$, and let $R$ be a ground set of $n$ elements with a value order and vectors $v:R\to F^d$. Run Algorithm 1 with sample size $k$ under a uniformly random arrival order. Then every element $e\in\mathrm{OPT}(R)$ is selected with probability
--   $$\Pr[e\in\mathrm{ALG}]=\frac1n\sum_{i=k+1}^{n}\frac{k}{i-1}.$$
--
--   This is identity (5) of §2.3, stated for an arbitrary sample size: conditional on $e$ arriving in position $i>k$, it is accepted with probability $k/(i-1)$ by Lemma 3 (iv) (since $e\in\mathrm{OPT}(X)$ for every $X\ni e$), it is never accepted in the sample, and its arrival position is uniform.
-- source:
--   K. Bérczi, S. Dughmi, V. Livanos, J. Soto, V. Verdugo, The Strong Secretary Conjecture is True for Linear Matroids, STOC 2027 submission #608, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/608.pdf, §2.3 Eq. (5) (PDF p. 12)

import Mathlib
import Definitions.hex_4c.hex_88.Def_LinMatroidSecretary_Online_Algorithm

namespace LinMatroidSecretary.Online

/-- (5) for every sample size `1 ≤ k < n`: Algorithm 1 selects every `e ∈ OPT(E)` with probability
`(1/n) ∑_{i=k+1}^{n} k/(i−1)`. -/
theorem sel_formula (F : Type*) [Field F] [Fintype F] (d n k : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    {R : Type*} [Fintype R] [LinearOrder R] (hR : Fintype.card R = n) (v : R → Fin d → F)
    (e : R) (he : e ∈ OPT F v Finset.univ) :
    selProb (alg1 (n := n) k) v e =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (k + 1) n, (k : ℝ) / ((i : ℝ) - 1) := by sorry

end LinMatroidSecretary.Online
