-- Prove2me | Theorems.hex_66.hex_c9.Thm_FiniteEnergyPlane_exists_real_smul_of_add_mem_range
-- name    : FiniteEnergyPlane.exists_real_smul_of_add_mem_range
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T21:22:19.349205+00:00
-- url     : https://prove2.me/theorems/66c9cab6-82d5-5974-94a2-c636e56b5948
-- title:
--   Frame coefficients of a vector in a real plane spanned by two frame vectors
-- statement:
--   Let $F$ be a real normed space and let $D_e,D_u,N:\mathbb{C}\to F$ be $\mathbb{R}$-linear maps such that $D_e$ is injective and $(a,b)\mapsto D_ua+Nb$ is injective on $\mathbb{C}^2$. Let $\gamma\in\mathbb{C}\setminus\{0\}$ and assume $D_u(i\gamma)\in D_e(\mathbb{C})$ and $N(1)\in D_e(\mathbb{C})$. Then for all $a,b\in\mathbb{C}$,
--   $$D_ua+Nb\in D_e(\mathbb{C})\ \Longrightarrow\ a\in\mathbb{R}\,i\gamma\ \text{ and }\ b\in\mathbb{R}.$$
--
--   Role: translates a totally real boundary condition $\xi\in T=D_e(\mathbb{C})$ for a field written in a frame $\xi=D_ua+Nb$ into scalar Riemann–Hilbert boundary conditions on the coefficients $a$ and $b$.
--
--   **Formalization Note** The maps are `ℂ →L[ℝ] F`; the conclusion is `∃ r s : ℝ, a = r • (Complex.I * γ) ∧ b = s • (1 : ℂ)`.
-- source:
--   Elementary linear algebra (used in H. Hofer, Invent. Math. 114 (1993), § 3)

import Mathlib

namespace FiniteEnergyPlane

/-- Let `De, Du, N : ℂ → F` be real-linear with `De` injective and `(a, b) ↦ Du a + N b` injective, let
`γ ≠ 0`, and suppose `Du (i γ)` and `N 1` lie in the range of `De`. If `Du a + N b` lies in the range of `De`,
then `a ∈ ℝ · iγ` and `b ∈ ℝ`. -/
theorem exists_real_smul_of_add_mem_range {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (De Du N : ℂ →L[ℝ] F) (hDe : Function.Injective De) (γ : ℂ) (hγ : γ ≠ 0)
    (hinj : ∀ a b : ℂ, Du a + N b = 0 → a = 0 ∧ b = 0)
    (hx : Du (Complex.I * γ) ∈ Set.range De) (hy : N 1 ∈ Set.range De)
    (a b : ℂ) (hab : Du a + N b ∈ Set.range De) :
    ∃ r s : ℝ, a = r • (Complex.I * γ) ∧ b = s • (1 : ℂ) := by
  sorry

end FiniteEnergyPlane
