-- Prove2me | Theorems.hex_6d.hex_8e.Thm_MetricSelfDualCompletion_Completion_Host_AG_fibre_power_sum
-- name    : MetricSelfDualCompletion.Completion.Host.AG.fibre_power_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:18:36.463577+00:00
-- url     : https://prove2.me/theorems/6d8e890b-2448-597d-bba0-227738020774
-- title:
--   Power sums over an additive coset of a finite subfield in characteristic 2
-- statement:
--   Let $s\ge 1$, $q=2^s$, let $L$ be a finite field with $|L|=q$ and let $K$ be a field of characteristic $2$ that is an $L$-algebra (so $L\hookrightarrow K$). Then for every $y\in K$ and every integer $0\le k\le 2q-2$,
--   $$\sum_{\beta\in L}(y+\beta)^k=\begin{cases}1,& k=q-1\text{ or }k=2q-2,\\ 0,&\text{otherwise.}\end{cases}$$
--   In particular the power sums $\sum_{\beta}(y+\beta)^k$, $k\le 2q-2$, do not depend on $y$. In the Garcia–Stichtenoth tower the $q$ roots of $T^q+T=c$ are exactly $y+\beta$, $\beta\in\mathbb F_q$, so this shows that the trace Gram matrix $\bigl(\operatorname{Tr}(z^{i+j})\bigr)_{0\le i,j<q}$ of the monomial basis $1,z,\dots,z^{q-1}$ of each step of the tower is constant (the anti-identity-type matrix with ones exactly where $i+j\in\{q-1,2q-2\}$).
-- source:
--   Garcia–Stichtenoth tower fibres, cf. Chao et al., Quasilinear encoding via short Cartier bases (§3, A1.2), and Stichtenoth, Algebraic Function Fields and Codes, Prop. 3.7.10

import Mathlib

namespace MetricSelfDualCompletion.Completion.Host.AG

theorem fibre_power_sum (s : ℕ) (L K : Type) [Field L] [Fintype L] [Field K] [CharP K 2]
    [Algebra L K] (hL : Fintype.card L = 2 ^ s) (hs : 1 ≤ s) (y : K) (k : ℕ)
    (hk : k ≤ 2 * 2 ^ s - 2) :
    ∑ β : L, (y + algebraMap L K β) ^ k =
      if k = 2 ^ s - 1 ∨ k = 2 * 2 ^ s - 2 then 1 else 0 := by sorry

end MetricSelfDualCompletion.Completion.Host.AG
