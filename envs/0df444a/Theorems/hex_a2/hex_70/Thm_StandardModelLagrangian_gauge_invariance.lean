-- Prove2me | Theorems.hex_a2.hex_70.Thm_StandardModelLagrangian_gauge_invariance
-- name    : StandardModelLagrangian.gauge_invariance
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T13:36:34.101416+00:00
-- url     : https://prove2.me/theorems/a270585a-b985-5cec-9d57-0dc5bfa8f1a5
-- title:
--   Gauge invariance of the Lagrangian (eqs. (28)–(30))
-- statement:
--   Eqs. (28)–(30): the Standard Model Lagrangian of eq. (1) is invariant under the gauge transformations. Concretely, for a smooth gauge function $u$ valued in unitary $2\times 2$ matrices with $\det u = 1$, a smooth real phase $\theta$, and a smooth gauge function $V$ valued in unitary $3\times 3$ matrices with $\det V = 1$, and for field data all of whose components are differentiable as functions of spacetime:
--
--   $$\mathcal{L}\big[(U(1)\otimes SU(2))\cdot d\big](x) = \mathcal{L}[d](x) \qquad\text{and}\qquad \mathcal{L}\big[SU(3)\cdot d\big](x) = \mathcal{L}[d](x),$$
--
--   with the transformed field data produced by `trafoEW u θ g₁ g₂ d` (eqs. (28)–(29)) and `trafoS V g d` (eq. (30)). This is the formal statement that the Lagrangian of eq. (1) is gauge invariant under the electroweak and strong gauge groups.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (28), (29) and (30), applied to the Lagrangian of eq. (1);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
import Definitions.hex_4c.hex_be.Def_StandardModelLagrangian_Covariant
import Definitions.hex_09.hex_f9.Def_StandardModelLagrangian_Gauge
import Definitions.hex_54.hex_95.Def_StandardModelLagrangian_GaugeTrafo
import Definitions.hex_25.hex_86.Def_StandardModelLagrangian_Lagrangian

namespace StandardModelLagrangian

variable (d : SMFieldData) (p : SMParameters)

/-- Eqs. (28)–(30): the Lagrangian is invariant under the `U(1) ⊗ SU(2)`
gauge transformation with `U⁻¹ = U†`, `det U = 1`, real `θ`, and under the
`SU(3)` gauge transformation with `V⁻¹ = V†`, `det V = 1`, for smooth gauge
functions and smooth fields. -/
theorem gauge_invariance (u : Spacetime → Matrix (Fin 2) (Fin 2) ℂ)
    (theta : Spacetime → ℝ) (V : Spacetime → Matrix (Fin 3) (Fin 3) ℂ)
    (hu : ∀ x, star (u x) * u x = 1 ∧ Matrix.det (u x) = 1)
    (hV : ∀ x, star (V x) * V x = 1 ∧ Matrix.det (V x) = 1)
    (hdu : ∀ i j : Fin 2, Differentiable ℝ (fun x => u x i j))
    (hdtheta : Differentiable ℝ theta)
    (hdV : ∀ i j : Fin 3, Differentiable ℝ (fun x => V x i j))
    (hB : ∀ μ : Fin 4, Differentiable ℝ (fun x => d.B x μ))
    (hW : ∀ μ : Fin 4, ∀ i j : Fin 2, Differentiable ℝ (fun x => d.W x μ i j))
    (hG : ∀ μ : Fin 4, ∀ i j : Fin 3, Differentiable ℝ (fun x => d.G x μ i j))
    (hphi : ∀ A : Fin 2, Differentiable ℝ (fun x => d.phi x A))
    (hlL : ∀ gen : Fin 3, ∀ A a : Fin 2, Differentiable ℝ (fun x => d.leptonL x gen A a))
    (heR : ∀ gen : Fin 3, ∀ a : Fin 2, Differentiable ℝ (fun x => d.eR x gen a))
    (hnuR : ∀ gen : Fin 3, ∀ a : Fin 2, Differentiable ℝ (fun x => d.nuR x gen a))
    (hqL : ∀ gen : Fin 3, ∀ A a : Fin 2, ∀ c : Fin 3,
      Differentiable ℝ (fun x => d.quarkL x gen A a c))
    (huR : ∀ gen : Fin 3, ∀ a : Fin 2, ∀ c : Fin 3,
      Differentiable ℝ (fun x => d.uR x gen a c))
    (hdR : ∀ gen : Fin 3, ∀ a : Fin 2, ∀ c : Fin 3,
      Differentiable ℝ (fun x => d.dR x gen a c))
    (x : Spacetime) :
    lagrangian (trafoEW u theta p.g1 p.g2 d) p x = lagrangian d p x
      ∧ lagrangian (trafoS V p.g3 d) p x = lagrangian d p x := by
  sorry

end StandardModelLagrangian
