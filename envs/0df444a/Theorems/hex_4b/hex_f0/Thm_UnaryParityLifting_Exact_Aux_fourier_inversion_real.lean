-- Prove2me | Theorems.hex_4b.hex_f0.Thm_UnaryParityLifting_Exact_Aux_fourier_inversion_real
-- name    : UnaryParityLifting.Exact.Aux.fourier_inversion_real
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:16.108462+00:00
-- url     : https://prove2.me/theorems/4bf082b7-330d-4b24-bff7-49b3cb2cccfd
-- title:
--   Walsh–Fourier inversion and $\|f\|_\infty\le\|f\|_1$
-- statement:
--   For every real function $f$ on the Boolean cube $\{0,1\}^n$ and every point $z$,
--   $$f(z)=\sum_{U\subseteq[n]}\widehat f(U)\chi_U(z),\qquad \widehat f(U)=\mathbb E_x[f(x)\chi_U(x)],\quad\chi_U(z)=(-1)^{\sum_{i\in U}z_i},$$
--   and consequently
--   $$|f(z)|\le\|f\|_1:=\sum_{U}|\widehat f(U)|.$$
--
--   The source uses both facts ("Fourier inversion gives $\|f\|_\infty\le\|f\|_1$", p.10) in Lemma 3.8 and Lemma 4.2.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.10, paragraph 'Fourier norm'

import Mathlib
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff

namespace UnaryParityLifting.Exact.Aux

theorem fourier_inversion_real {n : ℕ} (f : FourierEntropyApprox.Cube n → ℝ)
    (z : FourierEntropyApprox.Cube n) :
    f z = ∑ S : Finset (Fin n), FourierEntropyApprox.fourierCoeff f S * FourierEntropyApprox.walsh S z ∧
    |f z| ≤ FourierEntropyApprox.spectralNorm f := by sorry

end UnaryParityLifting.Exact.Aux
