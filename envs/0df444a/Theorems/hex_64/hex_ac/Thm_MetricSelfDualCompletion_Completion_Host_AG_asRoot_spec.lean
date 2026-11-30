-- Prove2me | Theorems.hex_64.hex_ac.Thm_MetricSelfDualCompletion_Completion_Host_AG_asRoot_spec
-- name    : MetricSelfDualCompletion.Completion.Host.AG.asRoot_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:03:07.473133+00:00
-- url     : https://prove2.me/theorems/64acc555-47b2-5d00-9885-9a13dd73ba90
-- title:
--   Artin–Schreier roots $y^{16}+y=A$ in $\mathbb F_{256}[[s]]$
-- statement:
--   Artin–Schreier roots in power series by fixed-point iteration.
--
--   Let $A\in\mathbb F_{256}[[s]]$ and $c\in\mathbb F_{256}$ with $A(0)=c^{16}+c$. Define the iterates
--   $$y_0=c,\qquad y_{k+1}=A+y_k^{16},$$
--   and let $y\in\mathbb F_{256}[[s]]$ be the power series whose $n$-th coefficient is the $n$-th coefficient of $y_{n+1}$ (the series `asRoot A c`). Then
--   $$y^{16}+y=A\qquad\text{and}\qquad y(0)=c .$$
--
--   So $y$ is the unique root of the Artin–Schreier equation $Y^{16}+Y=A$ with constant term $c$. The iterates converge $s$-adically, since $y_{k+1}-y_k=(y_1-y_0)^{16^k}$ is divisible by $s^{16^k}$; in particular the $n$-th coefficient is already final after $n+1$ steps. In the AG construction this gives the Taylor expansion of the tower coordinates at a good point $p$: $x_{i+1}$ is the root of $Y^{16}+Y=\varphi(x_i)$ through $p_{i+1}$. These are the series `ser p i` that enter the explicit generator values `agRow`.
-- source:
--   Garcia–Stichtenoth, J. Number Theory 61 (1996), second tower x_{i+1}^q + x_{i+1} = x_i^q/(x_i^{q-1}+1), q=16; Hensel-type s-adic solution of Artin–Schreier equations (Stichtenoth, Algebraic Function Fields and Codes, Prop. 3.7.8)

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows

namespace MetricSelfDualCompletion.Completion.Host.AG
open QEC.Coding
theorem asRoot_spec (A : PowerSeries F256) (c : F256)
    (hA : PowerSeries.constantCoeff A = c ^ 16 + c) :
    asRoot A c ^ 16 + asRoot A c = A ∧ PowerSeries.constantCoeff (asRoot A c) = c := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
