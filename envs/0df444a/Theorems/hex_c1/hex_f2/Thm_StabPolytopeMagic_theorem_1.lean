-- Prove2me | Theorems.hex_c1.hex_f2.Thm_StabPolytopeMagic_theorem_1
-- name    : StabPolytopeMagic.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:35.827571+00:00
-- url     : https://prove2.me/theorems/c1f25a2d-800c-5cda-938b-ec1b407d6eef
-- title:
--   Theorem 1 — purity threshold $\mathrm{Tr}(\rho^2)\le 1/(d-a_*)$ implies stabilizer, and $\sqrt{a_*/(d(d-a_*))}\le r_{\mathrm{in}}(K_n)\le\sqrt{0.5/(d(d-0.5))}$
-- statement:
--   **Theorem 1 (Purity threshold and inradius bounds).** Let $n\ge1$, $d=2^n$, and $a_*:=1/2.181847=0.458327\cdots$ (Eq. (4)). Then:
--
--   1. every $n$-qubit density operator $\rho$ with $\mathrm{Tr}(\rho^2)\le 1/(d-a_*)$ (Eq. (5)) belongs to the stabilizer polytope $\mathrm{STAB}_n$;
--   2. the centred stabilizer polytope $K_n=\mathrm{STAB}_n-I/d$ has Hilbert–Schmidt inradius (in the traceless Hermitian space)
--   $$\sqrt{\frac{a_*}{d(d-a_*)}}\ \le\ r_{\mathrm{in}}(K_n)\ \le\ \sqrt{\frac{0.5}{d(d-0.5)}}\qquad(6).$$
--
--   Differences from the source:
--   - encoding: n-qubit density operator, Tr(ρ²) → positive semidefinite complex 2^n×2^n matrix with trace 1, Re Tr(ρ²); reason: Lean convention; Tr(ρ²) is real for Hermitian ρ
--   - encoding: geometry (balls, inradius, polar, volume, gauge, Gaussian vectors, facets) in the (d²−1)-dimensional real space of traceless Hermitian operators with the Hilbert–Schmidt inner product → the same objects in Coord n = EuclideanSpace ℝ {σ ≠ I} through the normalized Pauli coordinates X ↦ (Re Tr(P_σ X)/√d)_{σ≠I}; reason: this coordinate map is a linear isometry of the traceless Hermitian space onto ℝ^{d²−1} (Pauli orthogonality Tr(P_σP_τ) = dδ_{στ}), so every metric, volume-ratio, polar and face notion is transported unchanged
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Theorem 1, p. 2

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix
open scoped ComplexOrder

/-- Theorem 1 (Purity threshold and inradius bounds), arXiv:2609.03944v3, p. 2. Let `n ≥ 1`,
`d = 2^n`, `a∗ = 1/2.181847` (Eq. (4)). Every `n`-qubit density operator `ρ` with
`Tr(ρ²) ≤ 1/(d − a∗)` (Eq. (5)) lies in `STAB_n`, and the Hilbert–Schmidt inradius of
`K_n = STAB_n − I/d` (in the traceless Hermitian space) satisfies
`√(a∗/(d(d − a∗))) ≤ r_in(K_n) ≤ √(0.5/(d(d − 0.5)))` (Eq. (6)). -/
theorem theorem_1 (n : ℕ) (hn : 1 ≤ n) :
    (∀ ρ : Mat n, ρ.PosSemidef → ρ.trace = 1 →
      (ρ * ρ).trace.re ≤ 1 / ((2 : ℝ) ^ n - aStar) → ρ ∈ STAB n) ∧
    Real.sqrt (aStar / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - aStar))) ≤ inradius (K n) ∧
    inradius (K n) ≤ Real.sqrt (0.5 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 0.5))) := by sorry

end StabPolytopeMagic
