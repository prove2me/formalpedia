-- Prove2me | Theorems.hex_63.hex_2b.Thm_LatticeTrotter_eq57_58_lattice_bound
-- name    : LatticeTrotter.eq57_58_lattice_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:31.491686+00:00
-- url     : https://prove2.me/theorems/632b8db1-d8f0-5fa4-912f-16465088efc3
-- title:
--   Eqs. (57)-(58): $\|\mathscr S(t)-e^{-itH}\|\le\sum_kn(2k-1)^p(ku)(2u)^p(2k-2)^p\frac{t^{p+1}}{(p+1)!}+\sum_kn(2k+1)^p(ku)(2u)^p(2k)^p\frac{t^{p+1}}{(p+1)!}$
-- statement:
--   Let $H$ be a normalized $n$-qubit lattice Hamiltonian, $A=H_{\mathrm{odd}}$, $B=H_{\mathrm{even}}$, and let $\mathscr S$ be a canonical product formula with $s$ stages, coefficients bounded by $u$ and order $p\ge1$ for this pair. Then for every $t\ge0$
--   $$\big\|\mathscr S(t)-e^{-itH}\big\|\le\sum_{k=1}^sn(2k-1)^p(ku)(2u)^p(2k-2)^p\frac{t^{p+1}}{(p+1)!}+\sum_{k=1}^sn(2k+1)^p(ku)(2u)^p(2k)^p\frac{t^{p+1}}{(p+1)!};$$
--   in particular the error is $O(nt^{p+1})$ for constant $s,p,u$.
--
--   Differences from the source:
--   - generalization: (s, p, u)-formula: order p for any H = A + B → order p for the pair (H_odd, H_even) only (F.HasOrderFor); reason: the proof (Theorems 1-2, Taylor remainder) uses only the order for the pair at hand; an (s, p, u)-formula has it
--   - reading: "the product-formula error scales like O(nt^{p+1})" after (58) → the explicit bound (57) + (58) only; reason: the O(nt^{p+1}) statement is an immediate consequence of the explicit sum for fixed s, p, u
--   - encoding: n-qubit lattice Hamiltonian H = Σ_{j=1}^{n−1} H_{j,j+1}, each H_{j,j+1} Hermitian, acting nontrivially only on qubits j, j+1, max_j ‖H_{j,j+1}‖ ≤ 1 → LatticeHam n with two-qubit terms h_j (4×4 matrices), H_{j,j+1} = embed n h_j j = I_{2^{j−1}} ⊗ h_j ⊗ I_{2^{n−j−1}} on the basis Fin n → Fin 2 (paper qubit q = coordinate q−1); IsNormalized: h_j Hermitian and ‖h_j‖ ≤ 1 for 1 ≤ j ≤ n−1; reason: an operator acting nontrivially only on qubits j, j+1 is exactly I ⊗ h ⊗ I for a two-qubit h, and ‖I ⊗ h ⊗ I‖ = ‖h‖
--   - generalization: H_odd = Σ_{k=1}^{n/2} H_{2k−1,2k}, H_even = Σ_{k=1}^{n/2−1} H_{2k,2k+1} (limits presuppose even n) → H_odd = Σ_{j odd, 1 ≤ j ≤ n−1} H_{j,j+1}, H_even = Σ_{j even, 1 ≤ j ≤ n−1} H_{j,j+1}, for every n ∈ ℕ (n ≤ 1: no bonds, H = 0); reason: for even n the sums are the paper's; odd n (and the trivial n ≤ 1) are added cases, so the statement specializes to the source
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Eqs. (57)-(58) (Section IV B), Supplementary Material p. S9 (PDF 16)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas
import Definitions.hex_8b.hex_46.Def_LatticeTrotter_Lattice

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Eqs. (57)-(58) (arXiv:1901.00564v2, Supplementary Material p. S9, PDF 16). For a normalized
`n`-qubit lattice Hamiltonian, `A = H_odd`, `B = H_even`, and a canonical formula `S` with `s`
stages, coefficients bounded by `u` and order `p ≥ 1` for this pair, for every `t ≥ 0`:
`‖S(t) − e^{−itH}‖ ≤ Σ_{k=1}^{s} n(2k−1)^p(ku)(2u)^p(2k−2)^p t^{p+1}/(p+1)!
                   + Σ_{k=1}^{s} n(2k+1)^p(ku)(2u)^p(2k)^p t^{p+1}/(p+1)!`. -/
theorem eq57_58_lattice_bound (n : ℕ) (L : LatticeHam n) (hL : L.IsNormalized) (F : Formula)
    (u : ℝ) (hu : F.CoeffBound u) (p : ℕ) (hp : 1 ≤ p) (hord : F.HasOrderFor L.Hodd L.Heven p)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖F.eval L.Hodd L.Heven t - U L.H t‖ ≤
      (∑ k ∈ Finset.Icc 1 F.s, (n : ℝ) * (2 * (k : ℝ) - 1) ^ p * ((k : ℝ) * u) * (2 * u) ^ p *
          (2 * (k : ℝ) - 2) ^ p * (t ^ (p + 1) / ((p + 1).factorial : ℝ))) +
      (∑ k ∈ Finset.Icc 1 F.s, (n : ℝ) * (2 * (k : ℝ) + 1) ^ p * ((k : ℝ) * u) * (2 * u) ^ p *
          (2 * (k : ℝ)) ^ p * (t ^ (p + 1) / ((p + 1).factorial : ℝ))) := by sorry

end LatticeTrotter
