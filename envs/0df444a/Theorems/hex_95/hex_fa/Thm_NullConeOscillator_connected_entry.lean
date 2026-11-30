-- Prove2me | Theorems.hex_95.hex_fa.Thm_NullConeOscillator_connected_entry
-- name    : NullConeOscillator.connected_entry
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:24:26.504432+00:00
-- url     : https://prove2.me/theorems/95fa8683-e1d9-5e26-93a0-c0e30c7f6789
-- title:
--   Connected vacuum entry of two rotated quadratic polynomial oscillator insertions
-- statement:
--   In the multivariate polynomial oscillator, write $V(p)=p(0)$ and $Q_i=w_i(X_i+\partial_i)$. Let $R_\eta$ substitute $X_k\mapsto\eta_kX_k$ for complex phase factors $\eta_k$, using the field inverse with $0^{-1}=0$. The connected quadratic entry is
--
--   $$
--   V\!\left(R_{\eta^{-1}}Q_i^2R_\eta Q_j^2 1\right)-V(Q_i^2 1)V(Q_j^2 1)
--   =\begin{cases}2w_j^4\eta_j^2,&i=j,\\0,&i\ne j.\end{cases}
--   $$
--
--   This computes the diagonal polynomial mode entry used in the radial limit.
-- source:
--   Original Prove2Me polynomial oscillator calculation motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Sec. 4.4, https://arxiv.org/html/2611.34924v1#S4.SS4.

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

theorem NullConeOscillator.connected_entry {ι : Type*} [DecidableEq ι] (width phase : ι → ℂ) (i j : ι) :
    let vacuum : MvPolynomial ι ℂ → ℂ := fun p => MvPolynomial.aeval (0 : ι → ℂ) p
    let coord : ℂ → ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ := fun w i p =>
      MvPolynomial.C w * (MvPolynomial.X i * p + MvPolynomial.pderiv i p)
    let square : ℂ → ι → MvPolynomial ι ℂ → MvPolynomial ι ℂ :=
      fun w i p => coord w i (coord w i p)
    let rotate : (ι → ℂ) → MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
      fun phase => MvPolynomial.bind₁ (fun i => MvPolynomial.C (phase i) * MvPolynomial.X i)
    let connected : (ι → ℂ) → (ι → ℂ) → ι → ι → ℂ := fun w phase i j =>
      vacuum (rotate (fun k => (phase k)⁻¹)
        (square (w i) i (rotate phase (square (w j) j 1)))) -
      vacuum (square (w i) i 1) * vacuum (square (w j) j 1)
    connected width phase i j = if i = j then 2 * width j ^ 4 * phase j ^ 2 else 0 := by sorry
