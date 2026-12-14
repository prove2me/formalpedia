-- Prove2me | Theorems.hex_6f.hex_ae.Thm_ExpProductFormula_eq_85
-- name    : ExpProductFormula.eq_85
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:24.02807+00:00
-- url     : https://prove2.me/theorems/6fae4fed-e3b0-5b46-8e39-c5d56d4feb9e
-- title:
--   Eq. (85): δ_{Aⁿ} = Aⁿ − (A − δ_A)ⁿ for every integer n
-- statement:
--   Let $\mathbb A$ be a complete normed algebra over $\Bbbk=\mathbb R$ or $\mathbb C$. (a) $\delta_{A^n}=A^n-(A-\delta_A)^n$, i.e. $L_A^n-(L_A-\delta_A)^n$, for every $A$ and every $n\ge0$. (b) For an invertible $u$, the hyperoperators $L_u$ and $u-\delta_u=L_u-\delta_u$ are invertible and $\delta_{u^n}=L_u^n-(L_u-\delta_u)^n$ for every integer $n$.
--
--   Differences from the source:
--   - generalization: c-numbers and operators (scalars unspecified) → elements of any complete normed algebra over 𝕜 = ℝ or ℂ (RCLike 𝕜), hyperoperators as continuous 𝕜-linear maps 𝔸 →L[𝕜] 𝔸; reason: specializes to real or complex matrices and bounded operators; the identity is algebraic
--   - encoding: an operator A inside a hyperoperator expression (e.g. 2A − δ_A, (A − δ_A)^n) → left multiplication L_A = lmul A : 𝔸 →L 𝔸 (so A − δ_A is right multiplication R_A); δ_A = ad A = L_A − R_A; reason: Sect. 5 convention (p. 11: hyperoperators act on dA); no instance changes
--   - reading: "for any integer n", proved by induction from n = 1 → n ∈ ℕ for every A, and n ∈ ℤ for an invertible A (zpow in the unit group of hyperoperators); reason: negative powers A^n are meaningful only for invertible A; n = 0 is the trivial case 0 = 1 − 1
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (85), p. 12

import Mathlib
import Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper

set_option autoImplicit false

namespace ExpProductFormula

/-- Eq. (85) (arXiv:math-ph/0506007v1, p. 12). Let `𝔸` be a complete normed algebra over
`𝕜 = ℝ` or `ℂ`, `L_A` left multiplication and `δ_A = [A, ·]` as hyperoperators (so the paper's
`A − δ_A` is `L_A − δ_A`, right multiplication by `A`).
(a) `δ_{Aⁿ} = Aⁿ − (A − δ_A)ⁿ` for every `n ≥ 0`.
(b) For every integer `n` (negative powers for an invertible `A = u`): with `L_u` and
`u − δ_u = L_u − δ_u` invertible hyperoperators, `δ_{uⁿ} = (L_u)ⁿ − (L_u − δ_u)ⁿ`. -/
theorem eq_85 {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] [CompleteSpace 𝔸] :
    (∀ (A : 𝔸) (n : ℕ), ad 𝕜 (A ^ n) = lmul 𝕜 A ^ n - (lmul 𝕜 A - ad 𝕜 A) ^ n) ∧
    ∀ u : 𝔸ˣ,
      ((lmulUnit 𝕜 u : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) = lmul 𝕜 (u : 𝔸) ∧
      ((rmulUnit 𝕜 u : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) = lmul 𝕜 (u : 𝔸) - ad 𝕜 (u : 𝔸) ∧
      ∀ n : ℤ, ad 𝕜 ((u ^ n : 𝔸ˣ) : 𝔸) =
        ((lmulUnit 𝕜 u ^ n : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) -
          ((rmulUnit 𝕜 u ^ n : (𝔸 →L[𝕜] 𝔸)ˣ) : 𝔸 →L[𝕜] 𝔸) := by sorry

end ExpProductFormula
