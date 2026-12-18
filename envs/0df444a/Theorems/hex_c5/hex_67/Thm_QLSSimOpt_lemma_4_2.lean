-- Prove2me | Theorems.hex_c5.hex_67.Thm_QLSSimOpt_lemma_4_2
-- name    : QLSSimOpt.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:09.879829+00:00
-- url     : https://prove2.me/theorems/c567dc13-e428-51f1-bee0-bdad61145b92
-- title:
--   Lemma 4.2 — kernel projection and pseudoinverse of H: explicit Pe and H⁺e, norm bounds (12)–(13), spectral gap √2/κ
-- statement:
--   Under the upper-bound normalization (after Proposition 2.3, p. 7): $\kappa\ge2$, $A$ Hermitian and invertible with $\|A\|\le1$ and $\|A^{-1}\|\le\kappa$, $b$ a unit vector, $s=\|A^{-1}b\|$, $D=A^2+\kappa^{-2}I$. For $H$, $e$, $P$, $u$ of (8):
--   * $Pe=(0,\ \kappa^{-2}D^{-1}b,\ \kappa^{-1}AD^{-1}b,\ 0)$ and $H^+e=(AD^{-1}b,0,0,0)$ (components $g=0,1,2,3$ of $G$) (11);
--   * $s^2/(2\kappa^2)\le\|Pe\|^2\le s^2/\kappa^2$ and $0<\|Pe\|^2\le1/2$ (12);
--   * $H^+u=0$ and $\|H^+e\|\le\|A^{-1}b\|$ (13);
--   * every nonzero eigenvalue $\lambda$ of $H$ satisfies $\sqrt2/\kappa\le|\lambda|\le\sqrt{1+\kappa^{-2}}$.
--
--   Differences from the source:
--   - encoding: G-components 0, 1, 2 of the triples in (11) → four components g = 0, 1, 2, 3 of `Fin 4 × ι` with component 3 equal to 0; reason: G is a two-qubit register whose |3⟩ is unused (p. 10); the printed triples omit the zero fourth component
--   - encoding: H⁺ (Moore–Penrose pseudoinverse) and P = Π_{ker H} → `pinv H` = (H†H)⁺H† with the spectral pseudoinverse of the Hermitian H†H, and `kerProj H` the matrix of the orthogonal projection onto ker H; reason: Mathlib has no matrix pseudoinverse; for Hermitian H this is the spectral pseudoinverse of §2.1
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
--   - encoding: standing normalization of Sections 3-5 (p. 7: A Hermitian, ‖A‖ ≤ 1, ‖A⁻¹‖ ≤ κ, κ ≥ 2, b unit) → the same assumptions as explicit hypotheses; reason: trap 19: the section preamble's assumptions are binders; nothing added
--   - encoding: "every nonzero eigenvalue λ of H" → every complex λ ≠ 0 with Hv = λv for some v ≠ 0; |λ| as the complex modulus; reason: H is Hermitian, so these are its nonzero (real) eigenvalues
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 4.2, p. 12

import Mathlib
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 4.2 (kernel projection and spectral gap), arXiv:2609.33686v1, p. 12, under the
upper-bound normalization (p. 7): `A` Hermitian and invertible, `‖A‖ ≤ 1`, `‖A⁻¹‖ ≤ κ`, `κ ≥ 2`,
`b` a unit vector, `s = ‖A⁻¹b‖`, `D = A² + κ⁻²I`. With `H, e, P, u` of (8):
`Pe = (0, κ⁻²D⁻¹b, κ⁻¹AD⁻¹b, 0)`, `H⁺e = (AD⁻¹b, 0, 0, 0)` (components `G = 0, 1, 2, 3`);
`s²/(2κ²) ≤ ‖Pe‖² ≤ s²/κ²`, `0 < ‖Pe‖² ≤ 1/2`; `H⁺u = 0`, `‖H⁺e‖ ≤ ‖A⁻¹b‖`; every nonzero
eigenvalue `λ` of `H` has `√2/κ ≤ |λ| ≤ √(1 + κ⁻²)`. -/
theorem lemma_4_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ) (A : Matrix ι ι ℂ)
    (b : EuclideanSpace ℂ ι) (hκ : 2 ≤ κ) (hA : A.IsHermitian) (hAu : IsUnit A)
    (hA1 : specNorm A ≤ 1) (hAinv : specNorm A⁻¹ ≤ κ) (hb : ‖b‖ = 1) :
    let H := auxH κ A
    let P := kerP κ A
    let e := inputE b
    let D := A * A + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
    let s := ‖act A⁻¹ b‖
    act P e = vec4 0 ((((κ ^ 2)⁻¹ : ℝ) : ℂ) • act D⁻¹ b) (((κ⁻¹ : ℝ) : ℂ) • act (A * D⁻¹) b) 0 ∧
    act (pinv H) e = vec4 (act (A * D⁻¹) b) 0 0 0 ∧
    s ^ 2 / (2 * κ ^ 2) ≤ ‖act P e‖ ^ 2 ∧ ‖act P e‖ ^ 2 ≤ s ^ 2 / κ ^ 2 ∧
    0 < ‖act P e‖ ^ 2 ∧ ‖act P e‖ ^ 2 ≤ 1 / 2 ∧
    act (pinv H) (targetU κ A b) = 0 ∧ ‖act (pinv H) e‖ ≤ ‖act A⁻¹ b‖ ∧
    ∀ (lam : ℂ) (v : EuclideanSpace ℂ (Fin 4 × ι)), v ≠ 0 → act H v = lam • v → lam ≠ 0 →
      Real.sqrt 2 / κ ≤ ‖lam‖ ∧ ‖lam‖ ≤ Real.sqrt (1 + (κ ^ 2)⁻¹) := by sorry

end QLSSimOpt
