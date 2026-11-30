-- Prove2me | Theorems.hex_b9.hex_4a.Thm_OAI_PowerSaving_convolution_main
-- name    : OAI.PowerSaving.convolution_main
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T16:33:13.24908+00:00
-- url     : https://prove2.me/theorems/b94afc5a-47ba-5598-b1dc-1ca7c0eadbd1
-- title:
--   Corollary 1.3 — exact linear convolution at every length with a power saving in the logarithm
-- statement:
--   OpenAI, p. 3: “**Corollary 1.3** (Exact convolution and polynomial multiplication). There is a single deterministic algorithm which, for every positive integer $n$ and every $a, b \in \mathbb{C}^n$, computes the linear convolution $c_k = \sum_{0 \le r,s < n,\ r+s=k} a_r b_s$, $0 \le k \le 2n-2$. Equivalently, it multiplies two complex polynomials of degree less than $n$. In the exact complex field-operation, specified-root, and address cost model above, with general field multiplication permitted for the pointwise products, the total running time, including scalar preparation, schedule construction, padding, and index work, is $O\big(n(\log n)^{\theta}(\log\log n)^{4-\theta}\big)$ $(n \to \infty)$, and hence is eventually $O(n(\log n)^{1-10^{-13}})$. This is a bilinear arithmetic algorithm, not an input-linear circuit: its pointwise products multiply a value linear in $a$ by a value linear in $b$.”
--
--   The statement `ConvGoal`: there are a program `order`, a program `solve` and a function $W : \mathbb{N} \to \mathbb{N}$ such that `ConvProgram order solve W` and `TimeBounds W` hold, in the machine of the bundle `Def_UniformFourier`. The two programs and $W$ are fixed before $n$, $x$ and $y$.
--
--   - **Correctness and resources.** There is a constant $c$ such that for every $n \ge 1$, writing $C = (n+2)^c$: $W(n) + 10(n+2) \le C$; the run of `order` on $n$ is valid, has peak at most $C$, and returns $D$ with $0 < D < 1024(2n-1)^3$ and $D \le C$; and for all $x, y \in \mathbb{C}^n$ the run of `solve` on $n$, the root $e^{2\pi i/D}$, $x$ (left-tagged) and $y$ (right-tagged) is valid, has peak at most $C$, satisfies (work of `order`) $+\,1 +$ (work of `solve`) $\le W(n)$, and returns exactly the array of length $2n-1$ with entries $\sum_{0 \le r,s < n,\ r+s=k} x_r y_s$.
--   - **Running time.** As $n \to \infty$, $W(n) = O\big(n(\ln n)^{\theta}(\ln\ln n)^{4-\theta}\big)$, $W(n) = O\big(n(\ln n)^{1-10^{-13}}\big)$ and $W(n) = o(n\ln n)$, with $\theta$ as in the paper's equation (1.1). The conjunct $o(n\ln n)$ is not printed in Corollary 1.3; it is included with the other two bounds.
--   - `order` may not multiply a left value by a right value; `solve` may. Nothing is required at $n = 0$.
--
--   *Formalization note.* The statement does not name polynomials: it asserts the coefficient sums $c_k$, not the sentence “Equivalently, it multiplies two complex polynomials of degree less than $n$” as a separate claim. That the algorithm is bilinear rather than input-linear is not a separate conjunct either; it is reflected only in the machine's tags, under which `solve` receives $x$ as left-tagged and $y$ as right-tagged values and its output is tagged "both".
--
--   *Formalization note.* One root is supplied and its order $D$ must be below $1024(2n-1)^3$. Corollary 1.3 itself prints no bound on the order; Section 5.5 (p. 24) states that the order satisfies “$D_* < 1024M^3 < 8192n^3$”, where $M = 2n-1$.
--
--   *Formalization note.* The machine of the bundle `Def_UniformFourier` is narrower than the paper's description in two ways: it has no instruction writing a single cell of an existing array at unit cost (arrays are made only by constructions that charge at least their length), and its word operations are only sum, truncated difference, product, quotient, remainder and less-than.
-- source:
--   OpenAI, An explicit power saving for the exact discrete Fourier transform, OpenAI Math Release preprint, September 25, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-explicit-power-saving-for-the-exact-discrete-Fourier-transform-September-25-2026/main.pdf, p. 3, Corollary 1.3; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/UniformFourier.lean (result family 130), Apache License 2.0

import Definitions.hex_78.hex_91.Def_UniformFourier

namespace OAI.PowerSaving

theorem convolution_main : ConvGoal := by
  sorry

end OAI.PowerSaving
