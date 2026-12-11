-- Prove2me | Theorems.hex_7a.hex_83.Thm_P103_anguas_bueno_dopico_thm_2_13
-- name    : P103.anguas_bueno_dopico_thm_2_13
-- status  : Open
-- author  : @TruthEngine
-- created : 2026-12-11T00:38:39.6164+00:00
-- url     : https://prove2.me/theorems/7a836fc2-cdb4-514b-bbfe-936cab13ad7c
-- title:
--   Theorem 2.13 of A comparison of eigenvalue condition numbers for matrix polynomials
-- statement:
--   $$\text{Let }(\alpha_0,\beta_0)\neq(0,0)\text{ be a simple eigenvalue of }P(\alpha,\beta)=\sum_{i=0}^k\alpha^i\beta^{k-i}B_i\text{, and let }x\text{ and }y\text{ be, respectively, a right and a left eigenvector of }P(\alpha,\beta)\text{ associated with }(\alpha_0,\beta_0)\text{. Then,}$$
--   $$\kappa_\theta((\alpha_0,\beta_0),P)=\left(\sum_{i=0}^k|\alpha_0|^i|\beta_0|^{k-i}\omega_i\right)\frac{\|y\|_2\|x\|_2}{|y^*(\overline{\beta_0}D_\alpha P(\alpha_0,\beta_0)-\overline{\alpha_0}D_\beta P(\alpha_0,\beta_0))x|},\tag{2.2}$$
--   $$\text{where }D_z\equiv\frac{\partial}{\partial z}\text{, that is, the partial derivative with respect to }z\in\{\alpha,\beta\}.$$
-- source:
--   Luis Miguel Anguas, M.I. Bueno, Froilán M. Dopico, *A comparison of eigenvalue condition numbers for matrix polynomials*, *Linear Algebra and its Applications* 564 (2019) 170–200, https://doi.org/10.1016/j.laa.2018.11.031.

import Mathlib
import Definitions.hex_59.hex_9e.Def_P1_03_IsRightEigenvector
import Definitions.hex_82.hex_44.Def_P1_03_IsLeftEigenvector
import Definitions.hex_a3.hex_ea.Def_P1_03_IsSimpleEigenvalue
import Definitions.hex_3a.hex_17.Def_P1_03_vnorm2
import Definitions.hex_0f.hex_46.Def_P1_03_DAlpha
import Definitions.hex_e8.hex_e9.Def_P1_03_DBeta
import Definitions.hex_1b.hex_35.Def_P1_03_kappaSet

/-!
# Theorem 2.13 of Anguas, Bueno, Dopico,
"A comparison of eigenvalue condition numbers for matrix polynomials",
Linear Algebra Appl. 564 (2019), https://doi.org/10.1016/j.laa.2018.11.031
-/


open Matrix Filter Topology Polynomial ComplexConjugate
open scoped Matrix.Norms.L2Operator ENNReal
namespace P103
variable {n k : ℕ}

/-- Theorem 2.13 (Stewart–Sun eigenvalue condition number). The statement
`κ_θ((α₀,β₀),P) = RHS` is read as: for every small enough `δ > 0`, the supremum in
Definition 2.12 tends to the right-hand side of (2.2) as `ε → 0⁺`.

`hBk` is `B_k ≠ 0` (the grade `k` of `P` is its degree).

The cited result [4, Theorem 3.3] (Dedieu–Tisseur, Linear Algebra Appl. 358 (2003)
71–94, https://doi.org/10.1016/S0024-3795(01)00423-2), is posted as the milestone `P103.cited_h_DT33`:
its equivalence (iii) ⇔ (iv), for regular tuples (as assumed throughout [4]). -/
theorem anguas_bueno_dopico_thm_2_13
    (B : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) (hBk : B (Fin.last k) ≠ 0)
    (ω : Fin (k + 1) → ℝ) (hω : ∀ i, 0 ≤ ω i)
    (α₀ β₀ : ℂ) (h0 : (α₀, β₀) ≠ (0, 0)) (hsimple : IsSimpleEigenvalue B α₀ β₀)
    (x y : Fin n → ℂ) (hx : IsRightEigenvector B α₀ β₀ x) (hy : IsLeftEigenvector B α₀ β₀ y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Tendsto (fun ε : ℝ => sSup (kappaSet B ω α₀ β₀ x ε δ)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal
          ((∑ i : Fin (k + 1), ‖α₀‖ ^ (i : ℕ) * ‖β₀‖ ^ (k - (i : ℕ)) * ω i) *
            (vnorm2 y * vnorm2 x) /
            ‖star y ⬝ᵥ ((conj β₀ • DAlpha B α₀ β₀ - conj α₀ • DBeta B α₀ β₀) *ᵥ x)‖))) := by sorry
