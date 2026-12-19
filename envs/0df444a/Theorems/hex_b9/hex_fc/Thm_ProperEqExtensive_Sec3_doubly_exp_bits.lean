-- Prove2me | Theorems.hex_b9.hex_fc.Thm_ProperEqExtensive_Sec3_doubly_exp_bits
-- name    : ProperEqExtensive.Sec3.doubly_exp_bits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:02:06.58489+00:00
-- url     : https://prove2.me/theorems/b9fc85d7-c496-5b03-a426-63d8aea9edde
-- title:
--   $\varepsilon$-proper best responses on the hypercube need $2^d-d$ bits
-- statement:
--   Consider the hypercube example after Definition 3.1, with $d+1$ coordinates: the strategy set is $S=\{0,1\}^{d+1}$, the utility vector is $u=-(1,2,4,\dots,2^{d})$, and $\varepsilon=\tfrac12$. Let $x$ be any $\tfrac12$-proper best response (Definition 3.1). If its last coordinate is a rational number $x[d]=q$, then the denominator of $q$ in lowest terms satisfies
--
--   $$\operatorname{den}(q)\ \ge\ 2^{\,2^{d}-d}.$$
--
--   In particular, writing $q$ down takes at least $2^{d}-d$ bits. This is the paper's claim that "any positive rational number less than $2^{d-1}/2^{2^{d-1}}$ requires exponentially many bits to represent, so no $\varepsilon$-proper best response is efficiently representable". It motivates the paper's switch to symbolic best responses and to computing the limit point (the proper equilibrium) directly.
--
--   **Formalization Note** The vertex set is the image of the Boolean vectors under `hcVec`, the hypothesis is `IsEpsProperBRVert` with $\varepsilon=1/2$, and the conclusion is stated on `q.den`. The paper's $d$ is $d+1$ here, so its bound $2^{d-1}/2^{2^{d-1}}$ reads $2^{d}/2^{2^{d}}$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 3, discussion after Definition 3.1, p. 7 (PDF p. 9).

import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive.Sec3

theorem doubly_exp_bits (d : ℕ) (x : Fin (d + 1) → ℝ)
    (hx : IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b))
      (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) x) (q : ℚ) (hq : x (Fin.last d) = q) :
    2 ^ (2 ^ d - d) ≤ q.den := by sorry

end ProperEqExtensive.Sec3
