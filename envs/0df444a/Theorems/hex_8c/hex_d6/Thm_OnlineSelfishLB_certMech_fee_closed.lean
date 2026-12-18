-- Prove2me | Theorems.hex_8c.hex_d6.Thm_OnlineSelfishLB_certMech_fee_closed
-- name    : OnlineSelfishLB.certMech_fee_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:23:45.655144+00:00
-- url     : https://prove2.me/theorems/8cd658a6-02f1-56a1-b973-fbddfa324195
-- title:
--   Closed form of the job fees of the certified-guess mechanism
-- statement:
--   Let $b=(b_1,\dots,b_m)$ be the reported speeds, let $s̄_i=2^{\lfloor\log_2 b_i\rfloor}$ be the rounded speeds, and let job $j$ (0-based) arrive with reported size $p_j>0$ after jobs $0,\dots,j-1$ with reported sizes $p_0,\dots,p_{j-1}$ and realized machines $\pi_0,\dots,\pi_{j-1}$. Write $K=\lfloor\log_2 m\rfloor+1$ for the number of levels, $r_k=s̄_1/2^{k-1}$ for the group speeds, $M_{[k]}=\{i : s̄_i\ge r_k\}$ for the feasible sets, $S_k=\sum_{i\in M_{[k]}}s̄_i$, $\Lambda=\Lambda_j$ for the certified guess of the mechanism `certMech`, $x_{ij}$ for its share of job $j$ on machine $i$, and $C_i=\big(\sum_{l<j,\ \pi_l=i}p_l\big)/b_i$ for the current completion times. Put
--
--   $$
--   V_k=\frac{1}{S_k}\sum_{i\in M_{[k]}}\frac{s̄_i}{b_i}.
--   $$
--
--   Then the job fee $Q_j$ charged by `certMech` (the Myerson fee of Lemma 18, $Q_j(p)=-\sum_i C_i x_{ij}(p)-p\,u(p)+\int_0^p u(t)\,dt$ with $u(t)=\sum_i x_{ij}(t)/b_i$) equals
--
--   $$
--   Q_j=-\sum_{i=1}^m C_i\,x_{ij}+\sum_{k=2}^{K}\mathbf 1[r_k\Lambda<p_j]\,(V_k-V_{k-1})\,r_k\Lambda .
--   $$
--
--   The unit processing time $u(t)$ is a step function of the reported size: it equals $V_{k(t)}$, where the level $k(t)$ drops below $k$ exactly when $t$ exceeds $r_k\Lambda$. This identity turns the integral in Lemma 18 into a sum of at most $K-1$ explicit terms. It is the computation behind the claim (Section 4.3) that the job fees can be computed in polynomial time.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Lemma 18 (Appendix D, p. 34: the fee formula), Lemma 1 (p. 5: Archer-Tardos payments) and Section 4.3 (pp. 16-17: fees and payments are computable in polynomial time), for the certified-guess mechanism certMech

import Mathlib
import Definitions.hex_13.hex_e9.Def_OnlineSelfishLB_CertMech

namespace OnlineSelfishLB

/-- Closed form of the job fee of `certMech` (Lemma 18's fee evaluated for the level-based
proportional allocation): with `V_k = (∑_{i ∈ M_[k]} s̄_i / b_i) / S_k` and `Λ = Λ_j`,
`Q_j = −∑_i C_i x_ij + ∑_{k=2}^{K} [r_k Λ < p_j] (V_k − V_{k−1}) r_k Λ`. -/
theorem certMech_fee_closed {m : ℕ} (b : Fin m → ℝ) (j : ℕ) (pre' : Fin (j + 1) → ℝ)
    (past : Fin j → Fin m) (hp : 0 < pre' (Fin.last j)) :
    let V : ℕ → ℝ := fun k => (∑ i ∈ feasibleSet b k, roundSpeed (b i) / b i) / levelCap b k
    let lam : ℝ := certLam b (extendSeq pre') j
    (certMech m).fee b j pre' past =
      -(∑ i, curCompletion b (Fin.init pre') past i * certFrac b (extendSeq pre') j i) +
        ∑ k ∈ Finset.Icc 2 (numGroups m),
          (if groupSpeed b k * lam < pre' (Fin.last j) then
            (V k - V (k - 1)) * (groupSpeed b k * lam) else 0) := by sorry

end OnlineSelfishLB
