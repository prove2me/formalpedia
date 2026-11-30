-- Prove2me | Theorems.hex_58.hex_f4.Thm_OAI_InternalCatalan_fixed_chebyshevU_typed_22
-- name    : OAI.InternalCatalan.fixed_chebyshevU_typed_22
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-07T22:00:51.47116+00:00
-- url     : https://prove2.me/theorems/58f4fbac-d1a9-48fa-b83a-bba64ac53d90
-- title:
--   OpenAI Catalan, §4.4 — the Chebyshev polynomial U₂₂ over ℤ, explicitly
-- statement:
--   Let $U_{22}\in\mathbb Z[x]$ be the Chebyshev polynomial of the second kind of degree $22$ (Mathlib's `Polynomial.Chebyshev.U ℤ 22`, defined by $U_0=1$, $U_1=2x$, $U_{n+2}=2xU_{n+1}-U_n$), and let $P$ be the explicit integer polynomial of the definitions bundle `OAICatalanChebyshevData` (`fixedChebyshevUData_22`, a sum of monomials $c_jx^j$ with the integer coefficients written out). Then
--
--   $$U_{22}=P .$$
--
--   The row polynomials of the fixed matrix $\mathcal B$ (paper, §4.4) are built from $t^{62}T_u(1/t)$ and $t^{62}U_{u-1}(1/t)$ for $u\le44$; OpenAI's certificate computes the needed $T_u$ and $U_u$ with explicit integer coefficients through the three-term recurrence, and this is one anchor of that computation.
--
--   OpenAI, p. 23: “These are ordinary integer polynomials: they are $E_m=t^{62}T_m(1/t)$ and $I_m=t^{62}U_{m-1}(1/t)$.”
--
--   **Formalization note.** The statement is an equality in $\mathbb Z[x]$. It is published separately only so that the per-row certificates, which need $U_u$ for $u$ up to $43$, can start the recurrence from here and stay within the verifier's time limit. Source: OpenAI, *Catalan's constant is irrational*, OpenAI Math Release, September 24, 2026, [github.com/openai/math](https://github.com/openai/math) (Apache License 2.0).
-- source:
--   OpenAI, Catalan's constant is irrational, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (paper: https://github.com/openai/math/blob/main/preprints/Catalans-constant-is-irrational-September-24-2026/paper.pdf; Lean: lean/OAI/NumberTheory/Catalan, Apache License 2.0), p. 23, §4.4 (the integer Chebyshev polynomials of the fixed rows), U_22

import Mathlib
import Definitions.hex_f8.hex_2b.Def_OAICatalanChebyshevData

namespace OAI.InternalCatalan

open Polynomial

theorem fixed_chebyshevU_typed_22 :
    Chebyshev.U ℤ 22 = fixedChebyshevUData_22 := by
  sorry

end OAI.InternalCatalan
