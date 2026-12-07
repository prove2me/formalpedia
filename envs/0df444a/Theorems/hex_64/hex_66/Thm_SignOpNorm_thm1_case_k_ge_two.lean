-- Prove2me | Theorems.hex_64.hex_66.Thm_SignOpNorm_thm1_case_k_ge_two
-- name    : SignOpNorm.thm1_case_k_ge_two
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:55:31.623821+00:00
-- url     : https://prove2.me/theorems/6466ccb4-7657-5c74-b0ed-f2b3516e2bbd
-- title:
--   Theorem 1, case $k\ge2$: $\|J\|_k=\tfrac12$, attained exactly by $\lambda x$
-- statement:
--   Let $k\ge2$. On $C^k(I)$ with the norm $N_k(f)=\sum_{j=0}^k\max_I|f^{(j)}|$:
--
--   1. **(U)** $|J(f)|\le\tfrac12N_k(f)$ for every $f\in C^k(I)$;
--   2. **(L)** for every $\varepsilon>0$ there is $f\in C^k(I)$, $f\not\equiv0$ on $I$, with $|J(f)|\ge(\tfrac12-\varepsilon)N_k(f)$;
--   3. **(E)** for $f\in C^k(I)$ with $f\not\equiv0$ on $I$:
--   $$|J(f)|=\tfrac12N_k(f)\iff\exists\,\lambda\ne0\ \forall x\in I:\ f(x)=\lambda x.$$
--
--   So the operator norm of $J$ on $C^k([-1,1])$, $k\ge2$, is $\tfrac12$, attained exactly by the nonzero multiples of $x$.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Theorem 1, case k>=2, parts (U), (L), (E)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem thm1_case_k_ge_two (k : ℕ) (hk : 2 ≤ k) :
    (∀ f : ℝ → ℝ, IsCk k f → |J f| ≤ 1 / 2 * normCk k f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk k f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (1 / 2 - ε) * normCk k f ≤ |J f|) ∧
    (∀ f : ℝ → ℝ, IsCk k f → (∃ x ∈ I, f x ≠ 0) →
      (|J f| = 1 / 2 * normCk k f ↔ ∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ I, f x = t * x)) := by sorry

end SignOpNorm
