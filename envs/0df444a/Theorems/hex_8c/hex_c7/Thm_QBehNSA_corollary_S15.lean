-- Prove2me | Theorems.hex_8c.hex_c7.Thm_QBehNSA_corollary_S15
-- name    : QBehNSA.corollary_S15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:13:52.876437+00:00
-- url     : https://prove2.me/theorems/8cc7b087-3713-56d2-a38c-fd55150cb432
-- title:
--   Corollary S15 — the synchronous binary sector is semialgebraic for $n\le3$ and nonsemialgebraic for $n\ge4$
-- statement:
--   Let $\mathcal C^{\mathrm{sync}}_t(n,2)=\mathcal C_t(n,n;2,2)\cap\{\text{synchronous}\}$ be the synchronous sector with $n$ inputs per party and two outputs, for $t\in\{q,qa,qc\}$. These sets are semialgebraic for $n\le3$ and nonsemialgebraic for $n\ge4$.
--
--   Differences from the source:
--   - encoding: an arbitrary complex Hilbert space in $\mathcal C_{qc}$ → a complete complex inner product space `H : Type` (universe 0); reason: every Hilbert space is unitarily equivalent to $\ell^2(I)$ for a set $I$ in `Type`, so the set is unchanged
--   - encoding: finite Boolean combinations of polynomial equations and inequalities with arbitrary real coefficients → the points whose sign vector under finitely many real polynomials lies in a given set of sign vectors; reason: a Boolean combination is decided by the signs of its polynomials, and each sign vector is a conjunction of sign conditions; the same sets
--   - reading: "the synchronous sector" $\mathcal C^{\mathrm{sync}}_t(n,2)$ → $\mathcal C_t(n,n;2,2)\cap\{p:p(1,0\mid i,i)=p(0,1\mid i,i)=0\ \forall i\}$; for $t=qa$ this is $\overline{\mathcal C_q}\cap\{\text{synchronous}\}$; reason: the proof's "the intermediate closed model is the same set" fits this reading
--   - generalization: $n\le3$ inputs per party ($n\ge1$) → every $n\in\mathbb N$ with $n\le3$, including the empty scenario $n=0$; reason: for $n=0$ the space of behaviors is a point and every subset is semialgebraic; the statement specializes to $1\le n\le3$
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Corollary S15, p. 13

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic

namespace QBehNSA

/-- **Corollary S15 (Threshold within the synchronous binary sector).** arXiv:2609.18865v1,
Corollary S15, p. 13. Let `C^sync_t(n, 2) = C_t(n, n; 2, 2) ∩ {synchronous}` be the synchronous
sector with `n` inputs per party and two outputs, `t ∈ {q, qa, qc}`. These sets are semialgebraic
for `n ≤ 3` and nonsemialgebraic for `n ≥ 4`. -/
theorem corollary_S15 (t : Model) (n : ℕ) :
    (n ≤ 3 → IsSemialgebraic (Csync t n)) ∧ (4 ≤ n → ¬ IsSemialgebraic (Csync t n)) := by sorry

end QBehNSA
