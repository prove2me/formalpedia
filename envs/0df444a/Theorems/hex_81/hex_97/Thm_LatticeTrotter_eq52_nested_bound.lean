-- Prove2me | Theorems.hex_81.hex_97.Thm_LatticeTrotter_eq52_nested_bound
-- name    : LatticeTrotter.eq52_nested_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:18.577047+00:00
-- url     : https://prove2.me/theorems/8197af94-d6c8-5392-9993-51ab0a9bfd6c
-- title:
--   Eq. (52): $\|\mathrm{Ad}_{\tau_1}\mathrm{ad}^{w_1}\cdots\mathrm{Ad}_{\tau_{2(k-1)}}\mathrm{ad}^{w_{2(k-1)}}(c_kA+d_{k-1}B)\|\le n(2k-1)^p(ku)(2u)^p$
-- statement:
--   Let $H$ be a normalized $n$-qubit lattice Hamiltonian, $A=H_{\mathrm{odd}}$, $B=H_{\mathrm{even}}$ (Eq. (51)), and let a canonical formula have $s$ stages and coefficients with $|a_j|,|b_j|\le u$. Fix $1\le k\le s$, $c_k=a_1+\dots+a_k$, $d_{k-1}=b_1+\dots+b_{k-1}$, and the generators of the first term of (48), from the outside in, $X_{2l-1}=ia_lA$, $X_{2l}=ib_lB$ ($l=1,\dots,k-1$), so that the conjugations compose to $P_{k-1}(\tau)^\dagger(\cdot)P_{k-1}(\tau)$. Then for every $p\in\mathbb N$, all $w_1,\dots,w_{2(k-1)}\in\mathbb N$ with $\sum_iw_i=p$ and all real $\tau_1,\dots,\tau_{2(k-1)}$,
--   $$\big\|\mathrm{Ad}_{e^{\tau_1X_1}}\mathrm{ad}^{w_1}_{X_1}\cdots\mathrm{Ad}_{e^{\tau_{2(k-1)}X_{2(k-1)}}}\mathrm{ad}^{w_{2(k-1)}}_{X_{2(k-1)}}(c_kA+d_{k-1}B)\big\|\le n(2k-1)^p(ku)(2u)^p.$$
--
--   Differences from the source:
--   - generalization: τ₁ = ⋯ = τ_{2(k−1)} = τ and p the order of the formula (Eq. (50)) → independent real τ₁, …, τ_{2(k−1)} and every p ∈ ℕ; reason: the argument (unitary Ad, support growth and the count of nonzero nested commutators) uses neither; τ_i = τ and p the order give the source
--   - reading: abbreviated Ad_{τ_i}ad^{w_i} (43) and the commutators [−ib_{k−1}H_even, ·] of (53) → Ad_{e^{τ_iX_i}} ad_{X_i}^{w_i} with X_{2l−1} = i a_l H_odd, X_{2l} = i b_l H_even (outermost first); reason: these are the conjugations of P_{k−1}(τ)† = e^{iτa₁A}e^{iτb₁B}⋯e^{iτb_{k−1}B} in (48)-(49) and their τ-derivatives (Proposition 1); the sign of the generator in (53) does not affect any norm
--   - encoding: (s, p, u)-formula (coefficients bounded by u) → F.CoeffBound u, 1 ≤ k ≤ F.s; order not assumed; reason: the bound uses only the coefficient bound
--   - encoding: n-qubit lattice Hamiltonian H = Σ_{j=1}^{n−1} H_{j,j+1}, each H_{j,j+1} Hermitian, acting nontrivially only on qubits j, j+1, max_j ‖H_{j,j+1}‖ ≤ 1 → LatticeHam n with two-qubit terms h_j (4×4 matrices), H_{j,j+1} = embed n h_j j = I_{2^{j−1}} ⊗ h_j ⊗ I_{2^{n−j−1}} on the basis Fin n → Fin 2 (paper qubit q = coordinate q−1); IsNormalized: h_j Hermitian and ‖h_j‖ ≤ 1 for 1 ≤ j ≤ n−1; reason: an operator acting nontrivially only on qubits j, j+1 is exactly I ⊗ h ⊗ I for a two-qubit h, and ‖I ⊗ h ⊗ I‖ = ‖h‖
--   - generalization: H_odd = Σ_{k=1}^{n/2} H_{2k−1,2k}, H_even = Σ_{k=1}^{n/2−1} H_{2k,2k+1} (limits presuppose even n) → H_odd = Σ_{j odd, 1 ≤ j ≤ n−1} H_{j,j+1}, H_even = Σ_{j even, 1 ≤ j ≤ n−1} H_{j,j+1}, for every n ∈ ℕ (n ≤ 1: no bonds, H = 0); reason: for even n the sums are the paper's; odd n (and the trivial n ≤ 1) are added cases, so the statement specializes to the source
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Eq. (52) (Section IV B), Supplementary Material p. S9 (PDF 16)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas
import Definitions.hex_8b.hex_46.Def_LatticeTrotter_Lattice

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Eq. (52) (arXiv:1901.00564v2, Supplementary Material p. S9, PDF 16). Normalized `n`-qubit
lattice Hamiltonian, `A = H_odd`, `B = H_even`; a canonical formula with coefficients bounded by
`u`; `1 ≤ k ≤ s`. With the generators of the first term of (48), from the outside in,
`X_{2l−1} = i a_l A`, `X_{2l} = i b_l B` (`l = 1, …, k−1`; here `X i` for `i = 0, …, 2k−3`), for
all `w_1, …, w_{2(k−1)}` with `Σ w_i = p` and all real `τ_1, …, τ_{2(k−1)}`:
`‖Ad_{e^{τ₁X₁}} ad_{X₁}^{w₁} ⋯ Ad_{e^{τ_{2(k−1)}X_{2(k−1)}}} ad_{X_{2(k−1)}}^{w_{2(k−1)}} (c_kA + d_{k−1}B)‖
  ≤ n(2k − 1)^p (ku)(2u)^p`. -/
theorem eq52_nested_bound (n : ℕ) (L : LatticeHam n) (hL : L.IsNormalized) (F : Formula)
    (u : ℝ) (hu : F.CoeffBound u) (k : ℕ) (hk : 1 ≤ k) (hks : k ≤ F.s) (p : ℕ)
    (w : Fin (2 * (k - 1)) → ℕ) (hw : ∑ i, w i = p) (τ : Fin (2 * (k - 1)) → ℝ) :
    let X : Fin (2 * (k - 1)) → QOp n := fun i =>
      if i.val % 2 = 0 then (Complex.I * ((F.a (i.val / 2 + 1) : ℝ) : ℂ)) • L.Hodd
      else (Complex.I * ((F.b (i.val / 2 + 1) : ℝ) : ℂ)) • L.Heven
    ‖compList (List.ofFn fun i : Fin (2 * (k - 1)) => AdExp (X i) (τ i) ∘ (ad (X i))^[w i])
        (((F.c k : ℝ) : ℂ) • L.Hodd + ((F.d (k - 1) : ℝ) : ℂ) • L.Heven)‖ ≤
      (n : ℝ) * (2 * (k : ℝ) - 1) ^ p * ((k : ℝ) * u) * (2 * u) ^ p := by sorry

end LatticeTrotter
