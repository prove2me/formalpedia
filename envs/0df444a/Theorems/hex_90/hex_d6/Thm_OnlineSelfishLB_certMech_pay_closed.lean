-- Prove2me | Theorems.hex_90.hex_d6.Thm_OnlineSelfishLB_certMech_pay_closed
-- name    : OnlineSelfishLB.certMech_pay_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:23:56.190485+00:00
-- url     : https://prove2.me/theorems/90d6e032-5cf3-5765-9e8a-02eede83caed
-- title:
--   Closed form of the machine payments of the certified-guess mechanism
-- statement:
--   Let $b=(b_1,\dots,b_m)$ be positive reported speeds and $p=(p_0,\dots,p_{n-1})$ positive job sizes, and fix a machine $i$. Let $L(u)$ be the expected load of machine $i$ under the mechanism `certMech` when machine $i$ reports speed $1/u$ and all other reports are fixed. The Archer–Tardos payment of `certMech` is $P_i=c\,L(c)-\int_1^c L(u)\,du$ with $c=1/b_i$.
--
--   The algorithm depends on machine $i$'s report only through its rounded speed $2^{\lfloor\log_2(1/u)\rfloor}$. Hence $L$ is constant on every dyadic piece $(2^{a-1},2^a]$, where it equals $L(2^a)$. Consequently the payment is the finite sum
--
--   $$
--   P_i=c\,L(c)-\begin{cases}\displaystyle\sum_{k=0}^{\lceil\log_2 c\rceil-1}L(2^{k+1})\big(\min(c,2^{k+1})-2^k\big), & c\ge 1,\\[2ex]
--   \displaystyle-\sum_{k=0}^{-\lceil\log_2 c\rceil}L(2^{-k})\big(2^{-k}-\max(c,2^{-k-1})\big), & c<1.\end{cases}
--   $$
--
--   The number of terms is $|\lceil\log_2 c\rceil|+1$, which is linear in the bit size of $b_i$. Each $L(2^a)=\sum_j p_j\,x_{ij}$ is an expected load evaluated at a power-of-two speed. This is the computation behind the claim (Section 4.3) that the machine payments can be computed in polynomial time.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 18 (Appendix D, p. 34: the fee formula), Lemma 1 (p. 5: Archer-Tardos payments) and Section 4.3 (pp. 16-17: fees and payments are computable in polynomial time), for the certified-guess mechanism certMech

import Mathlib
import Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech

namespace OnlineSelfishLB

/-- Closed form of the machine payment of `certMech`: the Archer–Tardos integral
`∫_1^c L(u) du` (`c = 1/b_i`) is a finite sum over the dyadic pieces `(2^{a−1}, 2^a]` between `1`
and `c`, on each of which the expected load `L` is constant, equal to `L(2^a)`. -/
theorem certMech_pay_closed {m : ℕ} (hm : 0 < m) (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (n : ℕ)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) :
    let L : ℝ → ℝ := fun u => atLoad (certAlg (m := m)) b p i u
    let c : ℝ := 1 / b i
    (certMech m).pay b n p i = c * L c -
      (if 1 ≤ c then
        ∑ k ∈ Finset.range (Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ ((k : ℤ) + 1)) * (min c ((2 : ℝ) ^ ((k : ℤ) + 1)) - (2 : ℝ) ^ (k : ℤ))
      else
        -∑ k ∈ Finset.range (1 - Int.clog 2 c).toNat,
          L ((2 : ℝ) ^ (-(k : ℤ))) * ((2 : ℝ) ^ (-(k : ℤ)) - max c ((2 : ℝ) ^ (-(k : ℤ) - 1)))) := by sorry

end OnlineSelfishLB
