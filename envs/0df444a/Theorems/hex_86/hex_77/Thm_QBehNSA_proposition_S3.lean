-- Prove2me | Theorems.hex_86.hex_77.Thm_QBehNSA_proposition_S3
-- name    : QBehNSA.proposition_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:44.528769+00:00
-- url     : https://prove2.me/theorems/86771417-06da-5dea-bc7a-a23a79bbe4ef
-- title:
--   Proposition S3 — for every $m\ge3$, four real symmetric projections on $\mathbb C^m$ sum to $(2-2/m)I$
-- statement:
--   For every integer $m\ge3$ there are four real symmetric orthogonal projections $P_1,\dots,P_4$ on $\mathbb C^m$ (real $m\times m$ matrices with $P_i^{\mathsf T}=P_i=P_i^2$) whose sum is $(2-2/m)I$.
--
--   Differences from the source:
--   - encoding: real symmetric orthogonal projections on $\mathbb C^m$ → real $m\times m$ matrices with $P^{\mathsf T}=P$ and $P^2=P$; reason: a real symmetric idempotent matrix acts on $\mathbb C^m$ as a selfadjoint idempotent; the same matrices
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Proposition S3, p. 7

import Mathlib

namespace QBehNSA

/-- **Proposition S3 (All discrete parameters).** arXiv:2609.18865v1, Proposition S3, p. 7.
For every integer `m ≥ 3` there are four real symmetric orthogonal projections on `ℂ^m` whose sum
is `(2 − 2/m) I`. Real symmetric idempotent `m × m` matrices act on `ℂ^m` as orthogonal
projections. -/
theorem proposition_S3 (m : ℕ) (hm : 3 ≤ m) :
    ∃ P : Fin 4 → Matrix (Fin m) (Fin m) ℝ,
      (∀ i, Matrix.transpose (P i) = P i ∧ P i * P i = P i) ∧
      ∑ i, P i = (2 - 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by sorry

end QBehNSA
