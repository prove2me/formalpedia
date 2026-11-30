-- Prove2me | Theorems.hex_6b.hex_5d.Thm_OpenProblems_QEDM050_claim
-- name    : OpenProblems.QEDM050.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:47:25.247652+00:00
-- url     : https://prove2.me/theorems/6b5dd53e-5847-40c7-9dcd-9539dd3d4958
-- title:
--   Is the Mandelbrot set decidable at Gaussian rationals?
-- statement:
--   Let $M=\{c\in\mathbb C:(f_c^{n}(0))_{n\ge0}\text{ bounded}\}$, $f_c(z)=z^2+c$. Prove or disprove that $M\cap\mathbb Q(i)$ is a decidable subset of $\mathbb Q(i)$. $\mathbb Q(i)\setminus M$ is r.e. For each $n$, the existence of an $n$-cycle with multiplier of modulus $\le1$ is decidable for algebraic $c$ (Tarski), and such a cycle forces $c\in M$. $M\cap\mathbb Z[i]$ is a finite, explicitly computable set (it contains the Misiurewicz points $-2,\pm i$, whose cycles are all repelling). So a positive answer would follow from (*): every $c\in(M\cap\mathbb Q(i))\setminus\mathbb Z[i]$ has a non-repelling cycle. Prove or disprove (*). (Example: $c=(37+16i)/100$ lies on the main cardioid with multiplier $(3+4i)/5$, a Siegel parameter.)
-- source:
--   QED open problem QED-M050, https://floration.github.io/QED/#QED-M050

import Mathlib
import Definitions.hex_ea.hex_af.Def_QED_M050

namespace OpenProblems.QEDM050
theorem claim : Claim := by sorry
end OpenProblems.QEDM050
