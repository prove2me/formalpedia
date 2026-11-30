-- Prove2me | Theorems.hex_6a.hex_af.Thm_CommutativeRankNC_Approximation_Aux_CIRC
-- name    : CommutativeRankNC.Approximation.Aux.CIRC
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:42:57.251178+00:00
-- url     : https://prove2.me/theorems/6aaf6e34-a3ac-449e-b5cd-07bdf2ceb0dc
-- title:
--   Uniform NC³ circuits computing the boosting iterate (up to a nonzero scalar)
-- statement:
--   This is the circuit-construction part of Theorem 1.1 (Section 5.3 of the paper): for each fixed $k\ge1$ the boosting algorithm of Theorem 5.4 is computed by a logspace-uniform family of Boolean circuits of polynomial size and depth $O(\log^3 N)$.
--
--   Fix $k\ge1$. There is a family $(F_N)_{N\ge0}$ of Boolean circuits, $F_N$ having $N$ input bits, such that $(F_N)$ is in uniform $\mathrm{NC}^3$ (logspace uniform, size $\le C(N+2)^d$, depth $\le C\,(\lfloor\log_2(N+2)\rfloor+1)^3$), and for all $n,m$ and every tuple $B=(B_1,\dots,B_m)$ of rational $n\times n$ matrices with input encoding $x=\mathrm{enc}(B)$ of length $N=|x|$, there is a nonzero rational $s$ such that
--
--   $$F_N(x)\ \text{encodes the matrix}\ \ s\cdot A_{T}(B),\qquad T=T_k(N)=2\cdot 50^k\,(\lfloor\log_2(kN+1)\rfloor+1),$$
--
--   where $A_j(B)$ is the $j$-th iterate of the boosting algorithm (initial matrix from the 4-wise independent sign family, each round choosing the first candidate $A+\ell\,B(b)$ of maximal rank over directions $b$ of the polarization family and $0\le\ell\le n$), and "encodes" means the output is the self-delimiting encoding of the matrix followed by zero padding.
--
--   The circuit runs the algorithm over the integers (clearing denominators and scaling, which explains the factor $s$), computes ranks via the characteristic polynomial of Gram matrices (Berkowitz's algorithm) and uses $O(\log N)$ rounds, each of depth $O(\log^2 N)$.
--
--   **Formalization Note** The number of rounds is the fixed schedule evaluated at the input length $N\ge n$; by rank monotonicity this only helps.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation of Theorem 5.4, pp. 23–24) and Theorem 1.1 (p. 2)

import Definitions.hex_ba.hex_64.Def_CommutativeRankNC_Approximation_BooleanNC
import Definitions.hex_1d.hex_3f.Def_CommutativeRankNC_Approximation_RationalInput
import Definitions.hex_ec.hex_be.Def_CommutativeRankNC_Approximation_Boosting

namespace CommutativeRankNC.Approximation

theorem Aux.CIRC (k : ℕ) (hk : 0 < k) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 3 F ∧
      ∀ (n m : ℕ) (B : Fin m → QMatrix n), ∃ s : ℚ, s ≠ 0 ∧
        EncodesMatrix (booleanEval (F (encodeInput B).length) (encodeInput B))
          (s • iterateMatrix k B (roundSchedule k (encodeInput B).length)) := by sorry

end CommutativeRankNC.Approximation
