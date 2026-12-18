-- Prove2me | Theorems.hex_5a.hex_d1.Thm_TriangleMagic_eq_C1_C3
-- name    : TriangleMagic.eq_C1_C3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:47.24681+00:00
-- url     : https://prove2.me/theorems/5ad1fd2b-4fb1-588d-9e77-aff9a61c21c0
-- title:
--   Eqs. (C1)-(C3): the state $\rho^*$ is a stabilizer state of purity $1/(d-1/2)$ on the boundary of the stabilizer polytope, and is strictly positive
-- statement:
--   **Appendix C, Eqs. (C1)–(C3).** Let $n\ge1$, $d=2^n$ and $\rho^*$ the state (C1). Then
--   1. $\rho^*=\frac1{d-1/2}I^{\otimes n}+\frac{1/2}{d-1/2}\big(|0\rangle\langle0|+|+\rangle\langle+|+|{+i}\rangle\langle{+i}|-2I\big)\otimes|0^{n-1}\rangle\langle0^{n-1}|$ (C2);
--   2. $\rho^*\in\mathrm{STAB}_n$ (it is a mixture of stabilizer pure states);
--   3. $\mathrm{Tr}(\rho^{*2})=1/(d-1/2)$;
--   4. $\mathrm{Tr}(\rho^*\sigma)\le\mathrm{Tr}(\rho^{*2})$ for every stabilizer state $\sigma$ (C3), and
--   5. equality holds for some pure stabilizer state $\sigma=|\phi\rangle\langle\phi|$ (e.g. $|0^n\rangle$; the paper's $\sigma_0\propto|0\rangle\langle0|,|+\rangle\langle+|,|{+i}\rangle\langle{+i}|$) — so $\rho^*$ lies on the boundary of the stabilizer polytope;
--   6. $\rho^*$ is strictly positive (positive definite, p. 4).
--
--   Differences from the source:
--   - reading: "lies at the boundary of the stabilizer polytope" and "strictly positive" (p. 4) → $\rho^*\in\mathrm{STAB}_n$, the supporting-hyperplane inequality (C3) for all $\sigma\in\mathrm{STAB}_n$ with equality attained at a pure stabilizer state, and $\rho^*$ positive definite; reason: this is what the paper proves ("we only need to show … (C3). And the equality can be satisfied by some $\sigma$"); membership is the convex combination (C1)
--   - encoding: the tensor factor order in (C1), (C2) → the single-qubit factor on the first qubit; reason: fixed qubit ordering
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Appendix C, Eqs. (C1)-(C3), p. 12

import Mathlib
import Definitions.hex_a8.hex_a2.Def_TriangleMagic_BoundaryState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Appendix C, Eqs. (C1)–(C3)** (arXiv:2512.16777v2, p. 12; strict positivity p. 4). With
`d = 2ⁿ`, the state `ρ*` of (C1) equals the form (C2), is a mixture of stabilizer states, has
purity `1/(d − 1/2)`, lies on the boundary of the stabilizer polytope — `Tr(ρ*σ) ≤ Tr(ρ*²)` for
every stabilizer state `σ` (C3), with equality for some pure stabilizer state `σ = |ϕ⟩⟨ϕ|` (the
paper's `σ₀ ∝ |0⟩⟨0|, |+⟩⟨+|, |+i⟩⟨+i|`) — and is strictly positive. -/
theorem eq_C1_C3 (n : ℕ) [NeZero n] :
    rhoStar n =
        (((1 : ℝ) / ((2 : ℝ) ^ n - 1 / 2) : ℝ) : ℂ) • (1 : Mat n) +
          (((1 / 2 : ℝ) / ((2 : ℝ) ^ n - 1 / 2) : ℝ) : ℂ) •
            embedFirst (proj ket0 + proj ketPlus + proj ketPlusI - (2 : ℂ) • 1) ∧
      rhoStar n ∈ (STAB : Set (Mat n)) ∧
      purity (rhoStar n) = 1 / ((2 : ℝ) ^ n - 1 / 2) ∧
      (∀ σ ∈ (STAB : Set (Mat n)), ovl (rhoStar n) σ ≤ purity (rhoStar n)) ∧
      (∃ σ ∈ stabProj n, ovl (rhoStar n) σ = purity (rhoStar n)) ∧
      (rhoStar n).PosDef := by sorry

end TriangleMagic
