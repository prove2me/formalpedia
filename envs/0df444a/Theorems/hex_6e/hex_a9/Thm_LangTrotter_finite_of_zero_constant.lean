-- Prove2me | Theorems.hex_6e.hex_a9.Thm_LangTrotter_finite_of_zero_constant
-- name    : LangTrotter.finite_of_zero_constant
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-01T21:11:57.614103+00:00
-- url     : https://prove2.me/theorems/6ea93eac-d495-59e5-9323-103e71ba8666
-- title:
--   Lang–Trotter: finitely many primes when the constant vanishes
-- statement:
--   Fix a nonsingular non-CM elliptic curve $E/\mathbb{Q}$ and an integer $a$. If the Lang–Trotter constant $C_{E,a}$ vanishes, then only finitely many good-reduction primes satisfy $a_p(E)=a$; equivalently, the counting function $\pi_{E,a}(N)$ is bounded. This is the zero-constant half of the Lang–Trotter statement. It is not a consequence of the ratio asymptotic alone, and it is where rational torsion can force the count to vanish (for example, a rational $2$-torsion point forces odd traces to be absent).
-- source:
--   S. Lang and H. Trotter, Frobenius distributions in GL2-extensions, LNM 504 (1976); S. Baier and M. Jones, IMRN 2009, 433–461, Conjecture 1 and Remark 1.

import Mathlib
import Definitions.hex_d7.hex_cf.Def_LangTrotter
open LangTrotter

namespace LangTrotter
theorem finite_of_zero_constant (A B a : ℤ)
    (hΔ : discriminant A B ≠ 0) (hNC : NonCM A B)
    (hC : langTrotterConstant A B a = 0) :
    ∃ K : ℕ, ∀ N : ℕ, count A B a N ≤ K := by sorry
end LangTrotter
