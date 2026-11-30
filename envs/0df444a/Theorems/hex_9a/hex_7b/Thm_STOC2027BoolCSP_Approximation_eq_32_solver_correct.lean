-- Prove2me | Theorems.hex_9a.hex_7b.Thm_STOC2027BoolCSP_Approximation_eq_32_solver_correct
-- name    : STOC2027BoolCSP.Approximation.eq_32_solver_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:37:59.781643+00:00
-- url     : https://prove2.me/theorems/9a7bb82d-53ed-5071-8c7e-420253c9eeaa
-- title:
--   Equation (32): the ellipsoid solver output is feasible and $\tau$-optimal
-- statement:
--   Fix $k\ge5$. Let $C$ be a normalized instance of signed $k$-conjunctions (nonnegative rational weights $w_C$ with $\sum_C w_C=1$), let $\mathcal F=\{G\in\mathcal A:G\succeq0\}$ be the feasible region of the relaxation (5), $f(G)=\sum_C w_C\,G_{z_C,z_C}$ its objective and $\mathrm{SDP}=\sup_{G\in\mathcal F}f(G)$ its value. For every rational $0<\tau\le1$, the rational matrix $G=\mathtt{sdpSolve}(C,\tau)$ produced by the explicit rounded ellipsoid solver (definition `STOC2027BoolCSP_Approximation_SDPSolver`) satisfies
--
--   $$
--   G\in\mathcal F\qquad\text{and}\qquad f(G)\ \ge\ \mathrm{SDP}-\tau .
--   $$
--
--   That is, the output satisfies every affine equation of $\mathcal A$ exactly, is positive semidefinite, and is $\tau$-optimal.
--
--   This is the correctness half of equation (32): together with a polynomial-time machine computing $\mathtt{sdpSolve}$ it yields the rational feasible $\tau$-optimal SDP solution used in Section 7. The proof is the Grötschel–Lovász–Schrijver volume argument, with the inner and outer radii supplied by Lemma 7.1.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.1, equation (32), printed p. 13 (Grötschel–Lovász–Schrijver 1988, Ch. 3; de Klerk–Vallentin 2016, Theorem 1.1)

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_d5.hex_97.Def_STOC2027BoolCSP_Approximation_InteriorPoint
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver

namespace STOC2027BoolCSP.Approximation

/-- Equation (32), analytic part (Section 7.1, printed p. 13): for every normalized conjunction
instance and every rational `0 < τ ≤ 1`, the explicit rounded ellipsoid solver `SDPSolver.sdpSolve`
returns a rational matrix in `𝓕` (affine equations exact, positive semidefinite) whose objective
is at least `SDP − τ`. -/
theorem eq_32_solver_correct (k : ℕ) (hk : 5 ≤ k) :
    ∀ C : ConjInstance k, C.Normalized → ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
      C.Feasible (ratToReal (SDPSolver.sdpSolve C τ)) ∧
      C.sdpValue - τ ≤ C.objective (ratToReal (SDPSolver.sdpSolve C τ)) := by sorry

end STOC2027BoolCSP.Approximation
