-- Prove2me | Theorems.hex_c1.hex_c5.Thm_RoughSurfaceScattering_Pimp_far_field_profile
-- name    : RoughSurfaceScattering.Pimp_far_field_profile
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T05:15:48.691346+00:00
-- url     : https://prove2.me/theorems/c1c56b51-b12e-5298-a0e4-ca732f429c44
-- title:
--   Smooth far-field profile of the impedance term P_k^+
-- statement:
--   Let $k>0$, $M\in\mathbb R$, and $c=\frac{1+i}{2\sqrt{\pi k}}$. Then there are $\delta>0$ and a $C^4$ function $V:\mathbb R^2\to\mathbb C$ such that, for all $z$ with $|z_1|>\delta^{-1}$ and $-1<z_2<M+1$,
--   $$P_k^+(z)+c\,e^{ik|z|}|z|^{-1/2}=e^{ik|z_1|}\,|z_1|^{-3/2}\,V\big(|z_1|^{-1},z_2\big).$$
--
--   This is the kernel input for `Pimp_far_field_remainder`. Its assembly evaluates the right-hand side near a fixed far point $z$ as $e^{ik|z_1|}|z_1|^{-3/2}$ times a jointly $C^4$ function of the parameters $(|z_1|^{-1},\operatorname{sgn}z_1,z_2)$ and the displacement. It then bounds the derivatives by compactness of the parameter set.
--
--   *Proof sketch.*
--   1. In the definition of $P_k^+$, substitute $t=s/r$ with $r=|z|$, $\varepsilon=1/r$ and $a=z_2$. This gives
--   $$P_k^+(z)=\frac{e^{ikr}r^{-1/2}}{\pi}\int_0^\infty s^{-1/2}e^{-ks}H(s,\varepsilon,a)\,ds,\qquad H=\frac{1+a\varepsilon+ia\varepsilon^2s}{\sqrt{\varepsilon s-2i}\,(\varepsilon s-i(1+a\varepsilon))^2}.$$
--   2. For small $|\varepsilon|$ and bounded $a$, the denominators stay away from $0$ and the square root stays off its branch cut. So $H$ is smooth, and its derivatives grow at most polynomially in $s$. Dominated differentiation then makes the integral $I(\varepsilon,a)$ smooth near $\{0\}\times[-1,M+1]$.
--   3. $H(s,0,a)=-\tfrac{1+i}{2}$, and $\int_0^\infty s^{-1/2}e^{-ks}ds=\sqrt{\pi/k}$. Hence $I(0,a)=-\pi c$, and by Hadamard's lemma $I(\varepsilon,a)=-\pi c+\varepsilon K(\varepsilon,a)$ with $K$ smooth.
--   4. Rewrite $r=|z_1|\sqrt{1+a^2\eta^2}$ with $\eta=|z_1|^{-1}$, and $e^{ikr}=e^{ik|z_1|}e^{ika^2\eta/(1+\sqrt{1+a^2\eta^2})}$. This produces the stated form with a $V$ that is smooth near $\{0\}\times[-1,M+1]$. Extend $V$ globally with a smooth cutoff.
-- source:
--   S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840 (Laplace-type representation of P_k^+ and its asymptotics); NIST DLMF 2.3 (Watson's lemma) and 5.9 (Gamma integral); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Pimp_far_field_profile (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ δ > 0, ∃ V : ℝ × ℝ → ℂ, ContDiff ℝ 4 V ∧
      ∀ z : R2, δ⁻¹ < |z 0| → -1 < z 1 → z 1 < M + 1 →
        Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
          Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        Complex.exp (Complex.I * k * |z 0|) * ((|z 0| ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * V (|z 0|⁻¹, z 1) := by
  sorry

end RoughSurfaceScattering
