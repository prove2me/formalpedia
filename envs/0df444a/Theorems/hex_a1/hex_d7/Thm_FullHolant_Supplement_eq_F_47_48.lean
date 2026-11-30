-- Prove2me | Theorems.hex_a1.hex_d7.Thm_FullHolant_Supplement_eq_F_47_48
-- name    : FullHolant.Supplement.eq_F_47_48
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:20:21.29839+00:00
-- url     : https://prove2.me/theorems/a1d7c07c-1ba8-5008-8ce1-99e04790278f
-- title:
--   Eqs. (F.47)–(F.48) — normalizing the endpoint coefficients of the Reed–Muller mountain
-- statement:
--   Let $A, B, c \in \mathbb{C}$ with $A \neq 0$ and $c \neq 0$. In the two-copy $X$-construction of Lemma F.9.11, closing one of the four opposite pairs leaves a logical coefficient tensor $h$ on three pair-choice bits. Its values are $AB + c^2$ at the two complementary strings $000, 111$ and $2c^2$ at the other six strings.
--
--   1. If $h$ is rank one, i.e. $h(y) = v_1(y_1)v_2(y_2)v_3(y_3)$ for some unary $v_k$, then
--   $$AB = c^2. \tag{F.47}$$
--   This comes from the vanishing $2\times 2$ minor through the complementary string $000$:
--   $$\det\begin{pmatrix} AB + c^2 & 2c^2 \\ 2c^2 & 2c^2 \end{pmatrix} = 2c^2(AB - c^2).$$
--   2. If $AB = c^2$ and $s^8 = c/A$, the transformation $(sD(s^{-2}))^{\otimes 8}$, which multiplies a weight-$k$ coefficient by $s^{8-2k}$, sends $A$ to $As^8 = c$ and $B$ to $Bs^{-8} = c$.
--   3. For every $s \neq 0$, the matrix $sD(s^{-2}) = \operatorname{diag}(s, s^{-1})$ satisfies
--   $$\operatorname{diag}(s, s^{-1})^{\mathsf T}\, X\, \operatorname{diag}(s, s^{-1}) = X, \tag{F.48}$$
--   so it belongs to $\mathrm{GO}(X)$.
--
--   Together these show that, outside the hardness outcome, the height-four Reed–Muller mountain can be normalized by a $\mathrm{GO}(X)$ change of basis to $c\,RM_8$.
--
--   **Formalization Note.** Bits are `Bool`, and matrix rows and columns are indexed with `false` first. $X$ is the published `matX`. Rank one is stated as an explicit factorization into three unaries.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.9.11, Equations (F.47) and (F.48) and the end of its proof (the 2×2 minor 2c²(AB−c²), the scaling by s^{8−2k}, and the GO(X) identity), pp.F-65–F-66 (PDF pp.83–84).

import Mathlib
import Definitions.hex_71.hex_d5.Def_FullHolant_KMatrix

set_option autoImplicit false

namespace FullHolant.Supplement

open FullHolant

/-- **Eqs. (F.47)–(F.48) (Lemma F.9.11).** A rank-one closure forces `AB = c²`; then
`s⁸ = c/A` normalizes both endpoints to `c`, and `diag(s, s⁻¹)` lies in `GO(X)` with
`diag(s,s⁻¹)ᵀ X diag(s,s⁻¹) = X`. -/
theorem eq_F_47_48 (A B c : ℂ) (hA : A ≠ 0) (hc : c ≠ 0) :
    ((∃ v : Fin 3 → Bool → ℂ, ∀ y : Fin 3 → Bool,
        (if y 0 = y 1 ∧ y 1 = y 2 then A * B + c ^ 2 else 2 * c ^ 2) = ∏ k, v k (y k)) →
      A * B = c ^ 2) ∧
    (∀ s : ℂ, s ^ 8 = c / A → A * B = c ^ 2 → A * s ^ 8 = c ∧ B * (s ^ 8)⁻¹ = c) ∧
    (∀ s : ℂ, s ≠ 0 →
      (Matrix.diagonal fun b : Bool => if b then s⁻¹ else s).transpose * matX *
        (Matrix.diagonal fun b : Bool => if b then s⁻¹ else s) = matX) := by sorry

end FullHolant.Supplement
