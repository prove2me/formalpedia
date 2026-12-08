-- Prove2me | Theorems.hex_85.hex_5b.Thm_TrotterError_proposition_J_1
-- name    : TrotterError.proposition_J_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:39.561209+00:00
-- url     : https://prove2.me/theorems/855b7a12-42d7-5386-a2f2-74326e322f33
-- title:
--   Proposition J.1 — fourth-order Suzuki, two summands: ‖S₄(t) − e^{−itH}‖ ≤ t⁵ Σ of eight nested commutators with the printed decimals
-- statement:
--   Let $A,B$ be Hermitian, $H=A+B$, $t\ge0$, and $S_4$ the fourth-order Suzuki formula (14) for $H_1=A$, $H_2=B$ ($S_2(t)=e^{-i\frac t2A}e^{-itB}e^{-i\frac t2A}$, $S_4(t)=S_2(u_2t)^2S_2((1-4u_2)t)S_2(u_2t)^2$, $u_2=1/(4-4^{1/3})$). Then
--   $$\|S_4(t)-e^{-itH}\|\le t^5\big(0.0047\|[A,[A,[A,[B,A]]]]\|+0.0057\|[A,[A,[B,[B,A]]]]\|+0.0046\|[A,[B,[A,[B,A]]]]\|+0.0074\|[A,[B,[B,[B,A]]]]\|$$
--   $$+0.0097\|[B,[A,[A,[B,A]]]]\|+0.0097\|[B,[A,[B,[B,A]]]]\|+0.0173\|[B,[B,[A,[B,A]]]]\|+0.0284\|[B,[B,[B,[B,A]]]]\|\big).$$
--
--   Differences from the source:
--   - reading: H a Hamiltonian with summands H_γ → every summand H_γ Hermitian; real-time evolution e^{−itH} = exp(t(−iH)); reason: standing assumption of Section 5 and Appendix J (pp. 37, 70): H and its summands are Hermitian
--   - encoding: decimal coefficients 0.0047, …, 0.0284 → the exact rationals 47/10000, …, 284/10000; reason: the printed numbers, exactly
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Proposition J.1, p. 73

import Definitions.hex_bb.hex_43.Def_TrotterError_Suzuki

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Proposition J.1** (Trotter error bound for the fourth-order Suzuki formula with two
summands), arXiv:1912.08854v3, pp. 73-74. Let `H = A + B` be a Hamiltonian (`A`, `B` Hermitian),
`t ≥ 0`, and `S₄(t)` the fourth-order Suzuki formula (14) for the summands `H_1 = A`, `H_2 = B`
(i.e. (305): `S₂(t) = e^{−i(t/2)A} e^{−itB} e^{−i(t/2)A}`, `S₄(t) = S₂(u₂t)² S₂((1−4u₂)t) S₂(u₂t)²`).
Then (319):
`‖S₄(t) − e^{−itH}‖ ≤ t⁵ (0.0047‖[A,[A,[A,[B,A]]]]‖ + 0.0057‖[A,[A,[B,[B,A]]]]‖
  + 0.0046‖[A,[B,[A,[B,A]]]]‖ + 0.0074‖[A,[B,[B,[B,A]]]]‖ + 0.0097‖[B,[A,[A,[B,A]]]]‖
  + 0.0097‖[B,[A,[B,[B,A]]]]‖ + 0.0173‖[B,[B,[A,[B,A]]]]‖ + 0.0284‖[B,[B,[B,[B,A]]]]‖)`. -/
theorem proposition_J_1 {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Op ι)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    ‖S4 ![A, B] t - U t (A + B)‖ ≤
      t ^ 5 * ((47 / 10000 : ℝ) * ‖comm A (comm A (comm A (comm B A)))‖ +
        (57 / 10000 : ℝ) * ‖comm A (comm A (comm B (comm B A)))‖ +
        (46 / 10000 : ℝ) * ‖comm A (comm B (comm A (comm B A)))‖ +
        (74 / 10000 : ℝ) * ‖comm A (comm B (comm B (comm B A)))‖ +
        (97 / 10000 : ℝ) * ‖comm B (comm A (comm A (comm B A)))‖ +
        (97 / 10000 : ℝ) * ‖comm B (comm A (comm B (comm B A)))‖ +
        (173 / 10000 : ℝ) * ‖comm B (comm B (comm A (comm B A)))‖ +
        (284 / 10000 : ℝ) * ‖comm B (comm B (comm B (comm B A)))‖) := by sorry

end TrotterError
