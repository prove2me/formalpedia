-- Prove2me | Theorems.hex_94.hex_95.Thm_LaverTable_FiniteTable_first_row_period_unbounded
-- name    : LaverTable.FiniteTable.first_row_period_unbounded
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-03T03:08:23.827168+00:00
-- url     : https://prove2.me/theorems/949519a4-6971-5542-9482-f42d97beccf6
-- title:
--   Divergence of first-row periods of Laver tables
-- statement:
--   This is the divergence statement for first-row periods of classical Laver tables, in the finitary language of the mission. Let $A_m$ denote the Laver table of size $2^m$, and let $p(m)$ be the period of its first row $a\mapsto 1\star_m a$. The assertion is
--
--   $$
--   \forall\, \text{family }(A_m)_m\ \forall k\in\mathbb{N}\ \exists m\in\mathbb{N},\quad p(m)\ge 2^{k}.
--   $$
--
--   In the formalization, $p(m)\ge 2^k$ is written out as: for every $p$ with `FirstZero 1 p` in $A_m$ (the least positive $p$ with $1\star_m p=0$), one has $2^k\le p$. The family is quantified over because the two defining equations determine the operation uniquely, so any family consists of the classical tables.
--
--   **Relation to the reference.** Under a rank-into-rank embedding $j\colon V_\lambda\to V_\lambda$, Laver proved this divergence: writing $\operatorname{crit}^*(j)=\{\gamma_0<\gamma_1<\cdots\}$ and $\gamma_{F(n)}=\kappa_n$, the function $F$ is total, and the first-row period of $A_m$ is governed by $F$; in particular $F(4)$ exists, which is exactly the statement $q(5)$ is defined. Dougherty proved $q(5)>\operatorname{Ack}(9,\operatorname{Ack}(8,\operatorname{Ack}(8,254)))$. Qi, *Notes on Laver Tables*, arXiv:2501.06733v5 (2026), Theorem 1.1, proves under I3 that $F(n)$ eventually dominates every computable function whose totality is provable in Peano Arithmetic, and in Section 3 improves the lower bound on the critical-point indices past $m_{\omega+2}(2)$, which exceeds Graham's number. Note that the symbol $q_n$ in that paper denotes a *basic Laver pattern*, not the threshold $q(n)$ of the Laver-table literature; the two should not be conflated.
--
--    No proof of the divergence of $(p(m))$ is known in ZFC, and it is the open problem behind this mission. The $k=5$ instance is precisely the existence of $q(5)$.
--
--   **Formalization Note** The predicate `FirstZero 1 p` is the least positive period of row $1$, so the conclusion $2^k\le p$ says the first-row period is at least $2^k$; this is $p(m)\ge 2^k$ for the unique classical table at stage $m$.
-- source:
--   R. Dougherty, Critical points in an algebra of elementary embeddings, arXiv:math/9205202 (1992), and II, arXiv:math/9503204 (1995); R. Laver, On the algebra of elementary embeddings of a rank into itself, arXiv:math/9204204 (1992); R. Qi, Notes on Laver Tables, arXiv:2501.06733v5 (2026), Theorem 1.1 and Section 3; OEIS A098820.

import Definitions.hex_16.hex_57.Def_LaverTable_Period
set_option autoImplicit false

namespace LaverTable.FiniteTable

/-- Divergence of first-row periods (the finitary shadow of Laver's theorem). For every family of classical Laver tables and every exponent `k`, some stage `m` has first-row period at least `2 ^ k`.

Known under I3 (Laver 1992; Dougherty 1993/1995; Qi 2026, arXiv:2501.06733), where it is the totality of the critical-sequence index function `F`. The statement is open in ZFC. -/
theorem first_row_period_unbounded (family : BinaryFamily) (k : Nat) :
    ∃ m : Nat, ∀ p, (family m).FirstZero 1 p → 2 ^ k ≤ p := by
  sorry

end LaverTable.FiniteTable
