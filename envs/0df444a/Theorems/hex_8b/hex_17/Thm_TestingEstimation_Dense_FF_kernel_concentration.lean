-- Prove2me | Theorems.hex_8b.hex_17.Thm_TestingEstimation_Dense_FF_kernel_concentration
-- name    : TestingEstimation.Dense.FF.kernel_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:34.861655+00:00
-- url     : https://prove2.me/theorems/8b17e215-5169-5fdf-891d-8ddf7ea5f10a
-- title:
--   Concentration of position-kernel averages over i.i.d. samples (Lemma 3.1 analogue)
-- statement:
--   Let $X$ be finite nonempty, $N\ge1$, $k\ge0$, and for every position tuple $i=(i_1,\dots,i_k)\in[N]^k$ let $g_i:X^k\to[0,1]$. For a sample $u\in X^N$ put
--
--   $$F(u)=\mathbb E_{i\in[N]^k}\,g_i(u_{i_1},\dots,u_{i_k}),\qquad E=\mathbb E_{i\in[N]^k}\,\mathbb E_{x\in X^k}\,g_i(x),$$
--
--   all averages uniform. Then:
--   1. (bounded differences) changing one coordinate $u_p$ changes $F$ by at most $k/N$;
--   2. (bias) $|\mathbb E_u F(u)-E|\le k^2/N$ for $u$ uniform in $X^N$;
--   3. (concentration) for every $t>0$,
--   $$\Pr_u\big[\,|F(u)-E|\ge t+k^2/N\,\big]\le 2\exp\big(-2t^2N/k^2\big).$$
--
--   This is the concentration lemma for a fixed assignment in the i.i.d.-sampling version of the subsampling theorem: injective position tuples see i.i.d. vertices, and the non-injective ones form a fraction at most $k^2/N$.
--
--   **Formalization Note** $u\circ i$ is the restriction of the sample to the positions $i$; probabilities are `mean`s of indicators. For $k=0$ the bound on the right is read with Lean's convention $x/0=0$.
-- source:
--   BCCFM arXiv:2608.00203, Lemma 3.1 and Section 4 (pp. 8-10), in an i.i.d.-positions form; used for Theorem 3 of Carenini et al. (STOC 2027 #583, p. 16)

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

namespace TestingEstimation.Dense.FF

theorem kernel_concentration {X : Type} [Fintype X] [Nonempty X] (N k : ℕ) (hN : 0 < N)
    (g : (Fin k → Fin N) → (Fin k → X) → ℝ) (hg : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1) :
    (∀ (u : Fin N → X) (p : Fin N) (a : X),
      |mean (fun i : Fin k → Fin N => g i (u ∘ i)) -
        mean (fun i : Fin k → Fin N => g i (Function.update u p a ∘ i))| ≤ (k:ℝ) / N) ∧
    |mean (fun u : Fin N → X => mean (fun i : Fin k → Fin N => g i (u ∘ i))) -
        mean (fun i : Fin k → Fin N => mean (fun x : Fin k → X => g i x))| ≤ (k:ℝ) ^ 2 / N ∧
    ∀ t : ℝ, 0 < t →
      mean (fun u : Fin N → X =>
        if t + (k:ℝ) ^ 2 / N ≤ |mean (fun i : Fin k → Fin N => g i (u ∘ i)) -
            mean (fun i : Fin k → Fin N => mean (fun x : Fin k → X => g i x))|
        then (1:ℝ) else 0) ≤ 2 * Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) := by sorry

end TestingEstimation.Dense.FF
