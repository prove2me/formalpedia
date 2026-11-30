-- Prove2me | Theorems.hex_65.hex_c1.Thm_STOC2027BoolCSP_Approximation_eq_32_solver_machine
-- name    : STOC2027BoolCSP.Approximation.eq_32_solver_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:37:58.654804+00:00
-- url     : https://prove2.me/theorems/65c1b153-2a44-5e7e-ab64-e76f7242f772
-- title:
--   Equation (32): a polynomial-time machine computes the ellipsoid solver
-- statement:
--   Fix $k\ge5$. There are one finite bit machine and one polynomial $P$ such that for every normalized conjunction instance $C$ and every rational $0<\tau\le1$, the machine, run on the binary code of $C$ followed by the binary code of $\tau$ with an empty random tape, halts within
--
--   $$
--   P\big(1+L+\lceil\log_2(1/\tau)\rceil\big)
--   $$
--
--   steps, $L$ the input code length, with the code of the matrix $\mathtt{sdpSolve}(C,\tau)$ (entries row by row in the order $e,d_1,\dots,d_n,z_1,\dots,z_M$) on its output stack. Here $\mathtt{sdpSolve}$ is the explicit rounded ellipsoid solver of the definition `STOC2027BoolCSP_Approximation_SDPSolver`.
--
--   This is the running-time half of equation (32) ("in time polynomial in the explicit instance bit length and $\log(1/\tau)$"): the solver performs $T=O(d^2\log(D/\tau))$ iterations on dyadic numbers with $p=2T+O(d)$ fractional bits, where $d\le D^2$ is the number of free coordinates and $D=n+1+M$, and each iteration is an exact rational pivoting test plus a rank-one update.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.1, equation (32), printed p. 13 (Grötschel–Lovász–Schrijver 1988, Ch. 3; de Klerk–Vallentin 2016, Theorem 1.1)

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_d5.hex_97.Def_STOC2027BoolCSP_Approximation_InteriorPoint
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver

namespace STOC2027BoolCSP.Approximation

/-- Equation (32), computational part (Section 7.1, printed p. 13): for each fixed `k`, one finite
bit machine computes the code of the ellipsoid solver's output `SDPSolver.sdpSolve C τ` from the code
of a normalized conjunction instance followed by the code of `τ`, deterministically (empty random
tape), within a fixed polynomial of the input length plus `log₂(1/τ)`. -/
theorem eq_32_solver_machine (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ C : ConjInstance k, C.Normalized →
      ∀ τ : ℚ, 0 < τ → τ ≤ 1 →
        Mach.HaltsWithin (C.code ++ ratCode τ) []
          (P.eval (1 + (C.code ++ ratCode τ).length + precBits τ))
          (gramCode (SDPSolver.sdpSolve C τ)) := by sorry

end STOC2027BoolCSP.Approximation
