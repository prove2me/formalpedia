-- Prove2me | Theorems.hex_8b.hex_07.Thm_CKKSPrecision_FourierUnits_Aux_cosZeta_one_eq_neg_log
-- name    : CKKSPrecision.FourierUnits.Aux.cosZeta_one_eq_neg_log
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:02:53.305758+00:00
-- url     : https://prove2.me/theorems/8b079e47-bbd8-4d9d-99ef-75b118d7dc37
-- title:
--   cosZeta at $s=1$: $-\log|1-e^{2\pi ix}|$
-- statement:
--   Let $x\in\mathbb R\setminus\mathbb Z$. The even periodic zeta function $\operatorname{cosZeta}(x,s)$, which for $\operatorname{Re}s>1$ is the Dirichlet series $\sum_{n\ge1}\cos(2\pi n x)\,n^{-s}$ and is continued analytically (it is holomorphic at $s=1$ because $x\notin\mathbb Z$), takes at $s=1$ the value
--
--   $$
--   \operatorname{cosZeta}(x,1)=-\log\bigl|1-e^{2\pi i x}\bigr| = -\log\bigl|2\sin(\pi x)\bigr| .
--   $$
--
--   Equivalently, the conditionally convergent series $\sum_{n\ge1}\cos(2\pi n x)/n$ sums to $-\log|1-e^{2\pi i x}|$, and the analytic continuation agrees with it at $s=1$. This is the classical evaluation behind the formula $L(1,\chi)=-\frac{\tau(\chi)}{f}\sum_{a}\bar\chi(a)\log|1-\zeta_f^a|$ for even primitive Dirichlet characters, which links Dirichlet $L$-values at $s=1$ to logarithms of cyclotomic units.
--
--   **Formalization Note** `HurwitzZeta.cosZeta` is Mathlib's even periodic zeta function on `UnitAddCircle`; the value is stated as a real number cast to $\mathbb C$.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, analytic input to Lemma 4.1 via Corollary 2.1 (p. 5) and Lemma 2.2 [CDPR16, Thm 2.8]; classical: Washington, Introduction to Cyclotomic Fields, Thm 4.9

import Mathlib

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Aux

theorem cosZeta_one_eq_neg_log (x : ℝ) (hx : ∀ n : ℤ, x ≠ n) :
    HurwitzZeta.cosZeta (x : UnitAddCircle) 1 =
      ((-Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I * x)‖ : ℝ) : ℂ) := by sorry

end CKKSPrecision.FourierUnits.Aux
