-- Prove2me | Theorems.hex_59.hex_8b.Thm_FullHolant_Supplement_lemma_F_10_3_synthesis_facts
-- name    : FullHolant.Supplement.lemma_F_10_3_synthesis_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:14:04.596349+00:00
-- url     : https://prove2.me/theorems/598b7668-3322-525c-ba4b-795d929e5d2c
-- title:
--   Theorem F.10.3 (synthesis facts) — charges add over factors, single-layer is closed under $\otimes$, $\mathrm{diag}(s,s^{-1}) \in GO(X)$, $M^{-1}(KF) = W^{-1}F$
-- statement:
--   Write $\mathrm{wt}(x)$ for the Hamming weight and $q_r(x) = 2\,\mathrm{wt}(x) - r$ for the doubled charge of $x \in \mathbb F_2^r$.
--
--   1. **Charges add over tensor factors.** For $x \in \mathbb F_2^r$ and $y \in \mathbb F_2^s$, the concatenation $xy$ satisfies
--   $$q_{r+s}(xy) = q_r(x) + q_s(y).$$
--   2. **A signed sum has a summand of that sign.** If integers $c_j$ ($j \in S$, $S$ finite) have positive sum, some $c_j$ is positive. If the sum is negative, some $c_j$ is negative.
--   3. **Single-layer is closed under tensor products.** If $f$ is supported on weight $w_1$ and $g$ on weight $w_2$, then $f \otimes g$ is supported on weight $w_1 + w_2$.
--   4. **A diagonal normalization in $GO(X)$.** For $s \neq 0$, $s\,D(s^{-2}) = \mathrm{diag}(s, s^{-1})$, and
--   $$\mathrm{diag}(s,s^{-1})^{\mathsf T}X\,\mathrm{diag}(s,s^{-1}) = X.$$
--   5. **One basis for both coordinates.** For invertible $K, W$ and any $F$, $(KW)^{-1}(KF) = W^{-1}F$.
--
--   Items 1–3 show that replacing signatures by their irreducible factors keeps both charge signs and keeps the set multilayer. Item 4 is the whole-set change of basis that turns the height-four mountain into $cRM_8$. Item 5 transfers a $K$-coordinate transformability basis $W$ to the ordinary basis $M = KW$.
--
--   **Formalization Note.** Concatenation is `Fin.append`, and $D(t) = \mathrm{diag}(1, t)$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.10.3 ('Both charge signs persist: a supported charge is the sum of the charges on its factor blocks, so a positive or negative sum has a factor of that sign. The set also remains multilayer, since a tensor product of single-layer signatures is single-layer ... the ordinary-coordinate basis matrix is M = KW. Since K^T K = X, M^{-1}(KF) = W^{-1}F'), pp.F-69–F-70 (PDF pp.87–88); completion of the height-four case ('sD(s^{-2}) = diag(s, s^{-1}) ∈ GO(X)'), p.F-68 (PDF p.86).

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Matrix Finset

namespace FullHolant.Supplement

theorem lemma_F_10_3_synthesis_facts :
    (∀ (r s : ℕ) (x : Fin r → Bool) (y : Fin s → Bool),
      2 * ((∑ i, (Fin.append x y i).toNat : ℕ) : ℤ) - (r + s : ℕ) =
        (2 * ((∑ i, (x i).toNat : ℕ) : ℤ) - r) + (2 * ((∑ i, (y i).toNat : ℕ) : ℤ) - s)) ∧
    (∀ {J : Type} (S : Finset J) (c : J → ℤ), 0 < ∑ j ∈ S, c j → ∃ j ∈ S, 0 < c j) ∧
    (∀ {J : Type} (S : Finset J) (c : J → ℤ), ∑ j ∈ S, c j < 0 → ∃ j ∈ S, c j < 0) ∧
    (∀ (r s w₁ w₂ : ℕ) (f : (Fin r → Bool) → ℂ) (g : (Fin s → Bool) → ℂ),
      (∀ x, f x ≠ 0 → ∑ i, (x i).toNat = w₁) → (∀ y, g y ≠ 0 → ∑ i, (y i).toNat = w₂) →
      ∀ x y, f x * g y ≠ 0 → ∑ i, (Fin.append x y i).toNat = w₁ + w₂) ∧
    (∀ s : ℂ, s ≠ 0 →
      s • !![(1 : ℂ), 0; 0, (s ^ 2)⁻¹] = !![s, 0; 0, s⁻¹] ∧
      (!![s, 0; 0, s⁻¹])ᵀ * !![(0 : ℂ), 1; 1, 0] * !![s, 0; 0, s⁻¹] = !![(0 : ℂ), 1; 1, 0]) ∧
    (∀ K W F : Matrix (Fin 2) (Fin 2) ℂ, IsUnit K.det → IsUnit W.det →
      (K * W)⁻¹ * (K * F) = W⁻¹ * F) := by sorry

end FullHolant.Supplement
