-- Prove2me | Theorems.hex_c2.hex_ab.Thm_RamanujanLostNotebook_PartI_lemma_8_2_3
-- name    : RamanujanLostNotebook.PartI.lemma_8_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:03:22.336125+00:00
-- url     : https://prove2.me/theorems/c2ab8a4b-8b65-4760-aafe-071b26ebea4c
-- title:
--   Gaussian formula for signed denominator continuants
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. The continuants have P_0=0,P_1=1,Q_0=Q_1=1, and T_N=(1+q^(N-1))*T_(N-1)-T_(N-2) for N>=2, for T=P,Q at a=0; at N>=2 the modified T_N(a) is T_N(0)+a*T_(N-1)(0). For |q|<1, N>=1, v>=0 and epsilon in {-1,0,1} with N-1=3v+epsilon, subtract the double sum over n,r>=0, n+r congruent to epsilon-1 modulo 3, of (-1)^((epsilon-1-n-r)/3)*q^(n(n+3)/2+r(r-1)/2)*[n+1,r]_q*[n+(N-2-n-r)/3,n]_(q^3), from the sum over n+r congruent to epsilon of (-1)^((epsilon-n-r)/3)*q^(n(n+1)/2+r(r-1)/2)*[n+1,r]_q*[n+(N-1-n-r)/3,n]_(q^3). This finite-support difference has sum (-1)^v*Q_N(0). Differs from the printed source: N>=1 is explicit, matching the generating function used in the proof. Negative upper Gaussian indices and the signed integer exponents are retained; no natural-number subtraction is substituted for them. The independent pre-compile audit confirms the boundary repair: at N=0 the printed residual is exactly 1, whereas the retained N>=1 formula has maximum residual 2.46e-91 on its 90-digit tests. These tests are numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: N>=1 is explicit, matching the generating function used in the proof. Negative upper Gaussian indices and the signed integer exponents are retained; no natural-number subtraction is substituted for them. The independent pre-compile audit confirms the boundary repair: at N=0 the printed residual is exactly 1, whereas the retained N>=1 formula has maximum residual 2.46e-91 on its 90-digit tests. These tests are numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.3, p. 201, eq. (8.2.8).

import Mathlib
import Definitions.hex_92.hex_2b.Def_RamanujanLostNotebook_PartI_ch08_ch08Gaussian
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_60.hex_1d.Def_RamanujanLostNotebook_PartI_ch08_ch08Q
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem lemma_8_2_3 (q : ℂ) (hq : ‖q‖ < 1) (N v : ℕ) (hN : 1 ≤ N) (epsilon : ℤ) (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hindex : (N : ℤ) - 1 = 3 * (v : ℤ) + epsilon) :
    HasSum (fun nr : ℕ × ℕ =>
      let n := nr.1
      let r := nr.2
      (if (epsilon - (n : ℤ) - (r : ℤ)) % 3 = 0 then
        (-1 : ℂ) ^ ((epsilon - (n : ℤ) - (r : ℤ)) / 3) * q ^ (n * (n + 1) / 2 + r * (r - 1) / 2) *
          ch08Gaussian q ((n : ℤ) + 1) r * ch08Gaussian (q ^ 3) ((n : ℤ) + ((N : ℤ) - 1 - (n : ℤ) - (r : ℤ)) / 3) n
      else 0) -
      (if (epsilon - 1 - (n : ℤ) - (r : ℤ)) % 3 = 0 then
        (-1 : ℂ) ^ ((epsilon - 1 - (n : ℤ) - (r : ℤ)) / 3) * q ^ (n * (n + 3) / 2 + r * (r - 1) / 2) *
          ch08Gaussian q ((n : ℤ) + 1) r * ch08Gaussian (q ^ 3) ((n : ℤ) + ((N : ℤ) - 2 - (n : ℤ) - (r : ℤ)) / 3) n
      else 0)) ((-1 : ℂ) ^ v * ch08Q q 0 N) := by sorry
end RamanujanLostNotebook.PartI
