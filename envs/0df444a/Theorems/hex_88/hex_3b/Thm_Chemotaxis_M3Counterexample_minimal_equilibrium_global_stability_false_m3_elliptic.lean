-- Prove2me | Theorems.hex_88.hex_3b.Thm_Chemotaxis_M3Counterexample_minimal_equilibrium_global_stability_false_m3_elliptic
-- name    : Chemotaxis.M3Counterexample.minimal_equilibrium_global_stability_false_m3_elliptic
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T05:58:25.492201+00:00
-- url     : https://prove2.me/theorems/883b6c7a-d794-5773-b524-1a986536bb84
-- title:
--   Failure of global attraction below the first-mode linear threshold for cubic chemotaxis in the parabolic-elliptic system
-- statement:
--   There exists a real chemotactic sensitivity $\chi$ with $0<\chi<2(1+\pi^2)$, where $\pi$ is the circle constant and $2(1+\pi^2)$ is the first-mode linear threshold for the fixed system, such that the following holds. It is not true that every bounded positive classical orbit $(U,V)$ of the parabolic-elliptic system with population mass one converges pointwise to the constant equilibrium $(1,1)$. Equivalently, there exist such an orbit and a spatial point $x\in\mathbb R$ for which $U(t,x)\to 1$ and $V(t,x)\to 1$ as $t\to+\infty$ do not both hold.
--
--   An orbit in this class consists of functions $U,V$ defined for every real time $t$ and every real spatial coordinate $x$. Each is strictly positive everywhere, continuously differentiable in time at each fixed spatial point, and twice continuously differentiable in space at each fixed time. There are finite real constants $C_U$ and $C_V$ such that $|U(t,x)|\le C_U$ and $|V(t,x)|\le C_V$ for all $t,x\in\mathbb R$. The equations hold for every $t,x\in\mathbb R$.
--
--   $$
--   \begin{aligned}
--   U_t &= U_{xx}-\chi\,\partial_x\!\left(\frac{U^3V_x}{1+V}\right),\\
--   0 &= V_{xx}-V+U.
--   \end{aligned}
--   $$
--
--   Here subscripts denote partial derivatives in the indicated variable, and $\partial_x$ differentiates the enclosed flux in space. The homogeneous Neumann conditions $U_x(t,0)=U_x(t,1)=V_x(t,0)=V_x(t,1)=0$ hold for every real $t$, as does the mass normalization $\int_0^1 U(t,x)\,dx=1$.
--
--   The result shows that being below the first-mode linear threshold does not guarantee pointwise global attraction to the constant equilibrium $(1,1)$ for every bounded positive classical orbit with population mass one in the parabolic-elliptic system. The orbit used is a nonconstant steady state.
--
--   See also Chen–Ruau–Shen II (arXiv 2604.02599v1), Theorem 2.5, PDF p. 13.
-- source:
--   Chemotaxis/Paper3/MinimalSteadyWACounterexample.lean, lines 434-468, Chemotaxis Lean formalization, commit 5321d0d3534f81b69039a6ee023513f69f93ab43

import Definitions.hex_6e.hex_27.Def_Chemotaxis_Paper3_MinimalSteadyWABlowup
import Definitions.hex_97.hex_be.Def_Chemotaxis_Paper3_MinimalSteadyWACounterexample_part2
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.M3Counterexample
open Filter Set Topology
open Chemotaxis.Wiener

theorem Chemotaxis.M3Counterexample.minimal_equilibrium_global_stability_false_m3_elliptic :
    ∃ χ : ℝ,
      0 < χ ∧
      χ < minimalChiLin ∧
      ¬ MinimalEquilibriumGloballyAttractsBoundedMassOneEllipticOrbitsM3 χ := by sorry
