-- Prove2me | Theorems.hex_8a.hex_50.Thm_TFIMPhaseDiagram_Classical_Supplement_cumulant_const_subgrad
-- name    : TFIMPhaseDiagram.Classical.Supplement.cumulant_const_subgrad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T07:05:51.645492+00:00
-- url     : https://prove2.me/theorems/8a508815-0f01-4c2d-9ddb-454d52f10e91
-- title:
--   Subgradient of the loop cumulant at constant fields
-- statement:
--   Let $\eta>0$ and let $\Lambda_\eta(f)=\log\mathbb E_{\sigma\sim\nu_\eta}e^{\langle f,\sigma\rangle}$ be the cumulant of the zero-parity loop measure on $L^2[0,1)$. Write $R(c)=\sqrt{\eta^2+c^2}$ and $\lambda(c)=\Lambda_\eta(c\mathbf 1)=\log\frac{\cosh R(c)}{\cosh\eta}$, so that $\lambda'(c)=c\tanh R(c)/R(c)$. Then for every constant $c\in\mathbb R$ and every $f\in L^2[0,1)$,
--
--   $$\Lambda_\eta(f)\ \ge\ \Lambda_\eta(c\mathbf 1)+\frac{c\tanh R(c)}{R(c)}\int_0^1\big(f(t)-c\big)\,dt .$$
--
--   Equivalently, the constant function $\lambda'(c)\mathbf 1$ is a subgradient of the convex functional $\Lambda_\eta$ at $c\mathbf 1$. This is the identity $\nabla\Lambda_{\nu_\eta}(c\mathbf 1)=\lambda'(c)\mathbf 1$ that the source derives from the Gateaux derivative of $\Lambda$ and the translation invariance of $\nu_\eta$. It is the convex-analysis input to the Fenchel–Young identity in the proof of Proposition 28.
--
--   **Formalization Note** $\Lambda_\eta$ is `cumulant η` and $\int_0^1 dt$ is the integral against `circleVolume`.
-- source:
--   'A computational phase diagram for the transverse field Ising model' (arXiv:2610.02079), proof of Proposition 28, p. 17: convexity and Gateaux derivative of Lambda_{nu_eta} ([31, Lemma 4.1]) together with translation invariance of nu_eta give grad Lambda(r 1) = (r tanh R(r)/R(r)) 1.

import Definitions.hex_d8.hex_f2.Def_TFIMPhaseDiagram_Classical_Supplement_pathSpace
open MeasureTheory

namespace TFIMPhaseDiagram.Classical.Supplement
theorem cumulant_const_subgrad (η : ℝ) (hη : 0 < η) (c : ℝ) (f : CircleL2) :
    cumulant η (constL2 c) + c * Real.tanh (Real.sqrt (η ^ 2 + c ^ 2)) / Real.sqrt (η ^ 2 + c ^ 2) *
      ∫ t, (f t - c) ∂circleVolume ≤ cumulant η f := by sorry
end TFIMPhaseDiagram.Classical.Supplement
