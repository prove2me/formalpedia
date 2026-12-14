-- Prove2me | Theorems.hex_b0.hex_f2.Thm_RamanujanLostNotebook_PartI_lemma_8_2_2
-- name    : RamanujanLostNotebook.PartI.lemma_8_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:03:27.387276+00:00
-- url     : https://prove2.me/theorems/b0f2aab5-84f7-4b2a-9ddb-e8f3c137b735
-- title:
--   Gaussian formula for signed numerator continuants
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. The continuants have P_0=0,P_1=1,Q_0=Q_1=1, and T_N=(1+q^(N-1))*T_(N-1)-T_(N-2) for N>=2, for T=P,Q at a=0; at N>=2 the modified T_N(a) is T_N(0)+a*T_(N-1)(0). For |q|<1, N>=0, v>=0 and epsilon in {-1,0,1} with N-1=3v+epsilon, the double sum over n,r>=0 with n+r congruent to epsilon modulo 3 of (-1)^((epsilon-n-r)/3)*q^(n(n+1)/2+r(r-1)/2)*[n+1,r]_q*[n+(N-1-n-r)/3,n]_(q^3) has sum (-1)^v*P_N(0). The division by three and signed powers are in the integers.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.2, p. 200, eq. (8.2.6).

import Mathlib
import Definitions.hex_92.hex_2b.Def_RamanujanLostNotebook_PartI_ch08_ch08Gaussian
import Definitions.hex_59.hex_17.Def_RamanujanLostNotebook_PartI_ch08_ch08P
import Definitions.hex_4a.hex_4b.Def_RamanujanLostNotebook_PartI_ch08_ch08PQ0
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem lemma_8_2_2 (q : ℂ) (hq : ‖q‖ < 1) (N v : ℕ)
    (epsilon : ℤ)
    (he : epsilon = -1 ∨ epsilon = 0 ∨ epsilon = 1)
    (hindex : (N : ℤ) - 1 = 3 * (v : ℤ) + epsilon) :
    HasSum (fun nr : ℕ × ℕ =>
      let n := nr.1
      let r := nr.2
      (if (epsilon - (n : ℤ) - (r : ℤ)) % 3 = 0 then
        (-1 : ℂ) ^ ((epsilon - (n : ℤ) - (r : ℤ)) / 3) *
          q ^ (n * (n + 1) / 2 + r * (r - 1) / 2) *
          ch08Gaussian q ((n : ℤ) + 1) r *
          ch08Gaussian (q ^ 3)
            ((n : ℤ) + ((N : ℤ) - 1 - (n : ℤ) - (r : ℤ)) / 3) n
      else 0)) ((-1 : ℂ) ^ v * ch08P q 0 N) := by sorry
end RamanujanLostNotebook.PartI
