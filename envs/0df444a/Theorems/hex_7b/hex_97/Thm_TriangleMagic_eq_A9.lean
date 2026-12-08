-- Prove2me | Theorems.hex_7b.hex_97.Thm_TriangleMagic_eq_A9
-- name    : TriangleMagic.eq_A9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:20.080728+00:00
-- url     : https://prove2.me/theorems/7b976db3-a66f-5304-bd33-d4bff2c81eee
-- title:
--   Eq. (A9) (corrected: product index $2^k\to2^i$): $3\cdot\#\{$nearest-neighbour stabilizer sets$\}=4(2^n-1)2^n\prod_{i=1}^n(2^i+1)=2^{O(n^2)}$
-- statement:
--   **Number of nearest-neighbour stabilizer sets (Appendix A 2, Eq. (A9)).** For every $n\ge1$, the number $N_n$ of sets $\{\psi_i,\psi_j,\psi_k\}$ of three $n$-qubit pure stabilizer states with $\mathrm{Tr}(\psi\psi')=1/2$ for any two distinct members (states counted as projectors, i.e. up to global phase) is
--   $$N_n=\tfrac43(2^n-1)\times\#\{\text{stabilizer states}\}=\tfrac43(2^n-1)\,2^n\prod_{i=1}^{n}(2^i+1),$$
--   stated as $3N_n=4(2^n-1)2^n\prod_{i=1}^n(2^i+1)$; moreover $N_n=2^{O(n^2)}$: there is a constant $C$ with $N_n\le2^{Cn^2}$ for all $n\ge1$.
--
--   Differences from the source:
--   - correction: (A9) prints $\prod_{i=1}^{n}(2^k+1)$ → $\prod_{i=1}^{n}(2^i+1)$; reason: typo in the bound variable: the number of $n$-qubit stabilizer states is $2^n\prod_{i=1}^n(2^i+1)$, which the paper itself writes as $\prod_{l=1}^n(2^l+1)$ on p. 2 ("$4(2^n-1)2^n\prod_{l=1}^n(2^l+1)$"); with $k$ free the printed product is $(2^k+1)^n$ and the equality with $\frac43(2^n-1)\#\{\text{stabilizer states}\}$ fails (e.g. $n=1$: 8 faces of the octahedron)
--   - encoding: the count $\frac43(2^n-1)\cdots$ → $3\cdot$`(nnTriples n).ncard`$=4(2^n-1)2^n\prod_{i\in[1,n]}(2^i+1)$ in $\mathbb N$, sets of projectors; reason: multiplying by 3 keeps the identity in $\mathbb N$; counting projectors identifies global phases as the paper's states do; `ncard` of an infinite set would be $0$, which the positive right-hand side excludes
--   - reading: "$=2^{O(n^2)}$" → $\exists\,C\in\mathbb N\ \forall n\ge1,\ N_n\le2^{Cn^2}$; reason: the standard meaning of the $O$-bound with one constant for all $n$
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Appendix A.2, Eq. (A9), p. 10

import Mathlib
import Definitions.hex_8e.hex_8b.Def_TriangleMagic_TriangleCriterion

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Appendix A 2, Eq. (A9)** (arXiv:2512.16777v2, p. 10). The number of nearest-neighbour
stabilizer sets `{ψᵢ, ψⱼ, ψₖ}` of `n` qubits is
`(4/3)(2ⁿ − 1) · #{stabilizer states} = (4/3)(2ⁿ − 1) 2ⁿ ∏_{i=1}^{n} (2ⁱ + 1)` (stated multiplied
by `3`), and this number is `2^{O(n²)}`. -/
theorem eq_A9 :
    (∀ n : ℕ, 1 ≤ n →
      3 * (nnTriples n).ncard = 4 * (2 ^ n - 1) * 2 ^ n * ∏ i ∈ Finset.Icc 1 n, (2 ^ i + 1)) ∧
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → (nnTriples n).ncard ≤ 2 ^ (C * n ^ 2) := by sorry

end TriangleMagic
