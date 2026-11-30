-- Prove2me | Theorems.hex_ac.hex_78.Thm_UnaryParityLifting_Exact_Aux_fourierCoeff_eq_zero_of_indep
-- name    : UnaryParityLifting.Exact.Aux.fourierCoeff_eq_zero_of_indep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:19.462537+00:00
-- url     : https://prove2.me/theorems/ac78f9be-5d16-421f-8416-e711780caf49
-- title:
--   Fourier coefficients vanish on coordinates a function ignores
-- statement:
--   Let $f:\{0,1\}^n\to\mathbb R$ not depend on the coordinate $i$, i.e. $f(z^{\oplus i})=f(z)$ where $z^{\oplus i}$ flips the $i$-th bit. Then $\widehat f(S)=0$ for every $S\ni i$.
--
--   This is the reason a multilinear polynomial of degree at most $R$ has no Fourier coefficients on sets $|U|>R$, used in Lemma 4.2 (p.14): "There are no coefficients with $|U|>R$, since $E$ has multilinear degree at most $R$".
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.14, proof of Lemma 4.2

import Mathlib
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff

namespace UnaryParityLifting.Exact.Aux

theorem fourierCoeff_eq_zero_of_indep {n : ℕ} (f : FourierEntropyApprox.Cube n → ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hf : ∀ z, f (Function.update z i (!z i)) = f z) :
    FourierEntropyApprox.fourierCoeff f S = 0 := by sorry

end UnaryParityLifting.Exact.Aux
