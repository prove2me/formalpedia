-- Prove2me | Theorems.hex_79.hex_02.Thm_SignOpNorm_thm1_case_k0
-- name    : SignOpNorm.thm1_case_k0
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:39:50.394195+00:00
-- url     : https://prove2.me/theorems/7902c9cf-0ec7-5391-b701-377d51651ddb
-- title:
--   Theorem 1, case $k=0$: $\|J\|_0=2$, not attained
-- statement:
--   On $C^0(I)$ with the norm $N_0(f)=\max_I|f|$:
--
--   1. **(U)** $|J(f)|\le 2\,N_0(f)$ for every $f\in C^0(I)$;
--   2. **(L)** for every $\varepsilon>0$ there is $f\in C^0(I)$, $f\not\equiv0$ on $I$, with $|J(f)|\ge(2-\varepsilon)N_0(f)$;
--   3. **(E)** no $f\in C^0(I)$ with $f\not\equiv0$ on $I$ satisfies $|J(f)|=2\,N_0(f)$.
--
--   So the operator norm of $J$ on $C^0([-1,1])$ is $2$ and is not attained.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Theorem 1, case k=0, parts (U), (L), (E)

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

namespace SignOpNorm

theorem thm1_case_k0 :
    (∀ f : ℝ → ℝ, IsCk 0 f → |J f| ≤ 2 * normCk 0 f) ∧
    (∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, IsCk 0 f ∧ (∃ x ∈ I, f x ≠ 0) ∧
      (2 - ε) * normCk 0 f ≤ |J f|) ∧
    (∀ f : ℝ → ℝ, IsCk 0 f → (∃ x ∈ I, f x ≠ 0) → |J f| ≠ 2 * normCk 0 f) := by sorry

end SignOpNorm
