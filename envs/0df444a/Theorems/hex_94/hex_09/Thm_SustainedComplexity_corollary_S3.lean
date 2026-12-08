-- Prove2me | Theorems.hex_94.hex_09.Thm_SustainedComplexity_corollary_S3
-- name    : SustainedComplexity.corollary_S3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:35.106228+00:00
-- url     : https://prove2.me/theorems/9409c8b3-946e-5c74-8390-0b2b0bf2879f
-- title:
--   Corollary S3 — almost every (P1)-(P3) Hamiltonian cannot be ε-approximately fast-forwarded with polynomial complexity
-- statement:
--   For almost all Hamiltonians $H$ satisfying (P1)-(P3) and any positive constant $\varepsilon<1-\exp(-O(n))$, $H$ cannot be $\varepsilon$-approximately fast-forwarded with complexity $G=\mathrm{poly}(n)$; the Hamiltonians that allow such fast-forwarding (including commuting, 1D finite-range quadratic fermionic and number-conserving quadratic bosonic ones) form a measure-zero set among all Hamiltonians satisfying (P1)-(P3). Formally: for $D\ge1$, open or periodic boundary conditions, $r\ge1$, $h_{\min}>0$, $0<\varepsilon<1$ and a budget $G(n)=an^d$, for all large lattice sides $L$ ($n=L^D$) the coefficient tuples in $[-1,1]^{|\mathcal P_r|}$ satisfying (P2) whose Hamiltonian is $\varepsilon$-approximately fast-forwardable with complexity $G(n)$ form a Lebesgue-null set.
--
--   Differences from the source:
--   - encoding: D-dimensional hypercubic lattice Λ with n vertices, periodic boundary conditions allowed → vertices Fin D → Fin L (n = L^D), ℓ¹ graph distance, open or periodic (Boolean parameter); reason: the paper's lattice; both boundary conditions are covered
--   - reading: any positive constant ε < 1 − exp(−O(n)); G = poly(n); for the system size n → a fixed ε ∈ (0, 1), any budget a·n^d (a, d ∈ ℕ), for all lattice sides L ≥ L₀ (L₀ depending on ε, a, d, D, r, h_min); D ≥ 1; reason: the statement is asymptotic in n = L^D, which needs D ≥ 1; every polynomial is bounded by some a·n^d
--   - generalization: fast-forwarding with a circuit of G two-qubit gates, for any time t and any initial state (Definition S5) → G two-qubit channels with arbitrary product ancillas, for every t ≥ 0 and every pure initial state; reason: fast-forwarding becomes easier, so its impossibility is a stronger statement that implies the paper's
--   - reading: almost all H satisfying (P1)-(P3); the listed fast-forwardable families form a measure-zero set → Lebesgue-null set of tuples in the cube [−1, 1]^{𝒫_r} satisfying (P2) and fast-forwardable; (P1), (P3), c_I = 0 built into 𝒫_r and the cube; reason: footnote 1; the second sentence is the same null-set statement, the families being illustrations whose fast-forwardability is cited from Refs. [29], [30]
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Corollary S3, SM p. 27 (PDF 36)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_b5.hex_04.Def_SustainedComplexity_Circuits
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Corollary S3** (generic no fast-forwarding). arXiv:2609.26885v2, Corollary S3, SM p. 27
(PDF 36).

Fix the dimension `D ≥ 1`, open or periodic boundary conditions, the range `r ≥ 1`, `h_min > 0`, a
constant `0 < ε < 1` and a polynomial gate budget `G(n) = a nᵈ`. For all sufficiently large lattice
sides `L` (`n = L^D`), the coefficient tuples `(c_P)_{P∈𝒫_r} ∈ [−1, 1]^{|𝒫_r|}` whose Hamiltonian
satisfies (P1)-(P3) (i.e. (P2) with `h_min`) and can be `ε`-approximately fast-forwarded with
complexity `G(n)` form a Lebesgue-null set: almost every (P1)-(P3) Hamiltonian cannot be
fast-forwarded with polynomial complexity, and the fast-forwardable ones form a measure-zero
set. -/
theorem corollary_S3 (D : ℕ) (hD : 1 ≤ D) (periodic : Bool) (r : ℕ) (hr : 1 ≤ r) (hmin : ℝ)
    (hhmin : 0 < hmin) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (a d : ℕ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      volume {c : pauliRange D L periodic r → ℝ | c ∈ coeffCube (pauliRange D L periodic r) ∧
        Extensive periodic r hmin (extendCoeff (pauliRange D L periodic r) c) ∧
        FastForwardable (hamOf (pauliRange D L periodic r) c) ε
          (a * Fintype.card (Site D L) ^ d)} = 0 := by sorry

end SustainedComplexity
