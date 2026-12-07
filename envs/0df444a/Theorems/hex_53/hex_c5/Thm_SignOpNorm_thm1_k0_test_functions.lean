-- Prove2me | Theorems.hex_53.hex_c5.Thm_SignOpNorm_thm1_k0_test_functions
-- name    : SignOpNorm.thm1_k0_test_functions
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-07T12:33:13.049163+00:00
-- url     : https://prove2.me/theorems/53c59eba-b501-5d81-ac36-cd9ce9f9b343
-- title:
--   Theorem 1, case $k=0$ (L): $J(g_n)=2-1/n$ with $N_0(g_n)=1$
-- statement:
--   For $n\ge1$ let $g_n(x)=\max(-1,\min(1,nx))$. Then $g_n$ is continuous on $I=[-1,1]$, odd, $|g_n|\le1$ on $I$, $g_n(1)=1$, hence $N_0(g_n)=1$. Moreover $h_{g_n}(x)=\min(2,2nx)$ for $x\in[0,1]$ and
--   $$J(g_n)=2-\frac1n.$$
--
--   These functions show that the constant $2$ for $k=0$ cannot be lowered.
-- source:
--   Unpublished research note "Operator Norm of Integration Against the Sign Function on C^k([-1,1])" (2026), Section 1, Proof of Theorem 1, case k=0, part (L)

import Definitions.hex_62.hex_87.Def_SignOpNorm_TestFunctions
open SignOpNorm

namespace SignOpNorm

theorem thm1_k0_test_functions (n : ℕ) (hn : 1 ≤ n) :
    IsCk 0 (gTest n) ∧ (∀ x : ℝ, gTest n (-x) = -gTest n x) ∧
    (∀ x ∈ I, |gTest n x| ≤ 1) ∧ gTest n 1 = 1 ∧ normCk 0 (gTest n) = 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, hfun (gTest n) x = min 2 (2 * (n : ℝ) * x)) ∧
    J (gTest n) = 2 - 1 / (n : ℝ) := by sorry

end SignOpNorm
