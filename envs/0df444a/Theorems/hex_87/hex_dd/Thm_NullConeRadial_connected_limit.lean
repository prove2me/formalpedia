-- Prove2me | Theorems.hex_87.hex_dd.Thm_NullConeRadial_connected_limit
-- name    : NullConeRadial.connected_limit
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:29:10.822368+00:00
-- url     : https://prove2.me/theorems/87dd1450-5ba3-4678-8d0e-52395aec0634
-- title:
--   Limit of the connected radial polynomial-oscillator vacuum correlation
-- statement:
--   Fix $s>0$. On the first $N$ radial modes, use the polynomial oscillator with coordinate $Q_k=w_k(X_k+\partial_k)$, width $w_k^2=1/(2s(k+1))$, and substitution phase $\eta_k=\exp(-i(k+1)/s)$. Let $V$ evaluate at the vacuum and let $R_\eta$ scale the polynomial variables by their phases. Then
--
--   $$
--   \sum_{i,j<N}\bigl[V(R_{\eta^{-1}}Q_i^2R_\eta Q_j^2 1)-V(Q_i^2 1)V(Q_j^2 1)\bigr]
--   \longrightarrow \frac{\operatorname{Li}_2(e^{-2i/s})}{2s^2}
--   $$
--
--   as $N\to\infty$. This identifies the cutoff sum of the connected operator entries with the established scalar radial limit.
-- source:
--   Original Prove2Me radial operator limit motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Sec. 4.4, https://arxiv.org/html/2611.34924v1#S4.SS4. Uses the accepted scalar graviton-pair theorem https://prove2.me/theorems/c1b9d971-782b-5980-85f6-5121843c87ef.

import Definitions.hex_d3.hex_3b.Def_NullConeGravity_pairRadialData
import Definitions.hex_b9.hex_f5.Def_NullConeGravity_dilog
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open NullConeGravity Filter
open scoped Topology

theorem NullConeRadial.connected_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun N : ℕ => ∑ i : Fin N, ∑ j : Fin N,
      let vacuum : MvPolynomial (Fin N) ℂ → ℂ := fun p => MvPolynomial.aeval (0 : Fin N → ℂ) p
      let coord : ℂ → Fin N → MvPolynomial (Fin N) ℂ → MvPolynomial (Fin N) ℂ := fun w i p =>
        MvPolynomial.C w * (MvPolynomial.X i * p + MvPolynomial.pderiv i p)
      let square : ℂ → Fin N → MvPolynomial (Fin N) ℂ → MvPolynomial (Fin N) ℂ :=
        fun w i p => coord w i (coord w i p)
      let rotate : (Fin N → ℂ) → MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
        fun phase => MvPolynomial.bind₁ (fun i => MvPolynomial.C (phase i) * MvPolynomial.X i)
      let connected : (Fin N → ℂ) → (Fin N → ℂ) → Fin N → Fin N → ℂ := fun w phase i j =>
        vacuum (rotate (fun k => (phase k)⁻¹)
          (square (w i) i (rotate phase (square (w j) j 1)))) -
        vacuum (square (w i) i 1) * vacuum (square (w j) j 1)
      let width : Fin N → ℂ := fun k => Real.sqrt (radialVar s (k : ℕ))
      let phase : Fin N → ℂ := fun k => Complex.exp (-Complex.I * ((k : ℕ) + 1 : ℂ) / (s : ℂ))
      connected width phase i j) atTop
      (𝓝 (dilog (Complex.exp (-2 * Complex.I / (s : ℂ))) / (2 * (s : ℂ) ^ 2))) := by sorry
