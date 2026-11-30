-- Prove2me | Theorems.hex_86.hex_eb.Thm_KallMayerSLP_ValueOfInfo_lpValue_jensen
-- name    : KallMayerSLP.ValueOfInfo.lpValue_jensen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:43:29.066854+00:00
-- url     : https://prove2.me/theorems/86ebf145-ce51-47c4-b25e-1aeb255b4a3e
-- title:
--   Jensen's inequality for the extended-real value of a linear program in its right-hand side
-- statement:
--   Let $M\in\mathbb R^{\iota\times\kappa}$ be a matrix (with finite index sets $\iota,\kappa$) and $d\in\mathbb R^{\kappa}$ a cost vector, and write
--   $$v(z)=\inf\{d^{\mathsf T}y : My=z,\ y\ge 0\}\in[-\infty,+\infty]$$
--   for the value of the linear program with right-hand side $z\in\mathbb R^{\iota}$, with $v(z)=+\infty$ when the program is infeasible and $v(z)=-\infty$ when it is unbounded. Let $\mu$ be a measure on $\mathbb R^r$ and $z:\mathbb R^r\to\mathbb R^{\iota}$ a map whose coordinates are $\mu$-integrable, with mean $\bar z=\int z\,d\mu$ (coordinatewise). Then
--   $$v(\bar z)\le\mathbb E_\mu\big[v(z(\xi))\big],$$
--   where the expectation of the extended-real function $\xi\mapsto v(z(\xi))$ is the platform's `eExp`: $\int f^+d\mu-\int f^-d\mu$ with Lebesgue integrals, and $+\infty$ whenever $\int f^+d\mu=+\infty$.
--
--   This is Jensen's inequality for the convex function $v$, which may take both infinite values. It is the convexity step behind $EV\le RS$ in Proposition 2.2 (only $T(\cdot),h(\cdot)$ random) and behind $EV\le WS$ in Proposition 2.3 (only $h(\cdot)$ random) of Kall and Mayer, Chapter 3.
--
--   **Formalization Note** The LP is indexed by arbitrary finite types `ι`, `κ` so that the stacked wait-and-see LP (with blocks `A, 0, T, W`) is a direct instance. No measurability of $\xi\mapsto v(z(\xi))$ and no finiteness of $\mu$ are assumed; the mean $\bar z$ is the coordinatewise Bochner integral.
-- source:
--   Kall & Mayer, Stochastic Linear Programming (2005), Chapter 3, proof of Proposition 2.2 (eq. (2.71)) and Proposition 2.3, p.245 (PDF 254): convexity of the LP value in the right-hand side and Jensen's inequality

import Mathlib
import Definitions.hex_49.hex_99.Def_KallMayerSLP_ValueOfInfo_eExp

open MeasureTheory Matrix

namespace KallMayerSLP.ValueOfInfo

theorem lpValue_jensen {r : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (d : κ → ℝ) (μ : Measure (Fin r → ℝ))
    (z : (Fin r → ℝ) → ι → ℝ) (hz : ∀ i, Integrable (fun ξ => z ξ i) μ) :
    sInf ((fun y : κ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) ''
        {y | 0 ≤ y ∧ M *ᵥ y = fun i => ∫ ξ, z ξ i ∂μ}) ≤
      eExp μ (fun ξ => sInf ((fun y : κ → ℝ => ((d ⬝ᵥ y : ℝ) : EReal)) ''
        {y | 0 ≤ y ∧ M *ᵥ y = z ξ})) := by sorry

end KallMayerSLP.ValueOfInfo
