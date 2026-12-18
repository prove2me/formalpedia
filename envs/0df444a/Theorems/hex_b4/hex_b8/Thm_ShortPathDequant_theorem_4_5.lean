-- Prove2me | Theorems.hex_b4.hex_b8.Thm_ShortPathDequant_theorem_4_5
-- name    : ShortPathDequant.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:03.084922+00:00
-- url     : https://prove2.me/theorems/b4b825bd-4368-53a4-9de5-f323933543a9
-- title:
--   Main result for weighted MAX-$k$-CSP: time $2^{(1-c)n+o(n)}$, $c=\min\{\gamma_\eta,\frac12h(\theta_\eta)\}$
-- statement:
--   Assume that the optimum value $H_{\min}$ is given. Fix $\eta\in(0,1)$. For every weighted MAX-$k$-CSP instance, an optimum assignment can be found with high probability in time $2^{(1-c)n+o(n)}$, where
--   $$c=\min\Bigl\{\gamma_\eta,\ \tfrac12h(\theta_\eta)\Bigr\},\qquad\gamma_\eta=\frac{2(1-\eta)^2}{\ln2}\cdot\frac1{\Lambda_{\max}^2D}\Bigl(\frac{|H_{\min}|}{\Sigma}\Bigr)^2,\qquad\theta_\eta=\frac{\eta|H_{\min}|}{\Lambda_{\max}\Sigma}.$$
--   Precisely, there is $f=o(n)$, depending only on $k$ and $\eta$, with the following property. For every instance with $m\ge1$ constraints on $n$ variables and every $\delta\in(0,1)$, the algorithm (rejection-sample a uniform point $x$ of $T_\eta$, enumerate $B_{\mathrm{light}}(x,r^{\mathrm{lip}}_\eta)$, stop at a point of value $H_{\min}$) outputs an optimum assignment within $2^{(1-c)n+f(n)}/\delta$ steps with probability at least $1-\delta$.
--
--   This is the paper's main result. Under the regularity and optimum-scale conditions of the short-path quantum algorithm for MAX-$k$-CSP, a classical algorithm attains the exponent $c$. Hence the quantum speedup is at most quadratic.
--
--   Differences from the source:
--   - reading: an optimum assignment can be found with high probability in time 2^{(1−c)n+o(n)} → ∃ f = o(n) such that for every δ ∈ (0,1) the algorithm outputs an optimum within 2^{(1−c)n+f(n)}/δ steps with probability ≥ 1 − δ; reason: the proof converts expected time to bounded error by Markov's inequality; this covers every constant failure probability and every failure probability 2^{−o(n)}
--   - encoding: an optimum assignment can be found (there is an algorithm) → the explicit algorithm of the proof (rejection-sample T_η using H_min, enumerate B_light(x, r^lip_η), stop at value H_min) with its step count; reason: the proof's algorithm is the witness; one step per evaluation of H and per enumerated point, poly(n) time each
--   - encoding: every weighted MAX-k-CSP instance → instances with m ≥ 1 constraints; reason: Σ, D, Λ_max and θ_η are undefined (0/0, empty maximum) when m = 0; the condition only excludes these undefined cases
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem 4.5, p. 21 (PDF 23)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem 4.5** (Main result for weighted MAX-k-CSP), arXiv:2604.12131v1, p. 21 (PDF 23).

`H_min` is given. Fix `k` and `η ∈ (0, 1)`. There is `f = o(n)` (depending only on `k, η`) such
that for every weighted MAX-k-CSP instance with `m ≥ 1` constraints on `n` variables and every
`δ ∈ (0, 1)`, the algorithm `lipOutput`/`lipSteps` (rejection-sample a uniform point `x` of `T_η`
using `H_min`, enumerate `B_light(x, r^lip_η)`, stop at a point of value `H_min`) outputs an optimum
assignment within `2^{(1−c)n + f(n)}/δ` steps with probability at least `1 − δ`, where
`c = min{γ_η, ½ h(θ_η)}`, `γ_η = (2(1 − η)²/ln 2)(1/(Λ_max² D))(|H_min|/Σ)²` and
`θ_η = η|H_min|/(Λ_max Σ)`. -/
theorem theorem_4_5 (k : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (I : WCSP n k), 0 < I.m →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : ℕ → Ω → Cube n), IsUniformSource P Z →
          1 - δ ≤ P.real {ω |
            (∃ y, I.lipOutput η (fun j => Z j ω) = some y ∧ I.H y = Hmin I.H) ∧
            I.lipSteps η (fun j => Z j ω)
              ≤ ENNReal.ofReal (2 ^ ((1 - I.c η) * n + f n) / δ)} := by sorry

end ShortPathDequant
