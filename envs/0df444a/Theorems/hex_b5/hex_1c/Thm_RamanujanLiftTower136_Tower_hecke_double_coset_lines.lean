-- Prove2me | Theorems.hex_b5.hex_1c.Thm_RamanujanLiftTower136_Tower_hecke_double_coset_lines
-- name    : RamanujanLiftTower136.Tower.hecke_double_coset_lines
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:33:52.975144+00:00
-- url     : https://prove2.me/theorems/b51cbb18-7198-546d-83c0-cc2c3fe17faf
-- title:
--   Prop 4.2 (local): $U\,\mathrm{diag}(p,1)\,U=\coprod_{L\subset\mathbb F_p^2} M_L U$ over $\mathbb Z_p$
-- statement:
--   This formalizes the local double-coset decomposition in the proof of Proposition 4.2,
--   $$U\,\mathrm{diag}(\pi,1)\,U=\coprod_{j=1}^{p+1}(x_j)_P\,U,\qquad U=\mathrm{GL}_2(\mathcal O_{F,P}),$$
--   in the completion $\mathcal O_{F,P}\simeq\mathbb Z_p$ with $\pi=p$. The right cosets are indexed by the lines of $\mathbb F_p^2$, matching the norm-$P$ right ideals of Lemma 4.1.
--
--   **Setting.** Let $p$ be prime, $U=\mathrm{GL}_2(\mathbb Z_p)$, and for $M\in M_2(\mathbb Z_p)$ let $\bar M\in M_2(\mathbb F_p)$ be its reduction modulo $p$.
--
--   **Statement.**
--
--   1. **Double coset.** A matrix $M\in M_2(\mathbb Z_p)$ satisfies $\det M\in p\,\mathbb Z_p^\times$ if and only if
--   $$M\in U\begin{pmatrix}p&0\\0&1\end{pmatrix}U .$$
--
--   2. **The line of a coset.** For such $M$, the column space $\operatorname{im}\bar M$ is a line in $\mathbb F_p^2$.
--
--   3. **Cosets are lines.** For $M,M'$ in the double coset, $M'\in MU$ if and only if $\operatorname{im}\bar M=\operatorname{im}\bar M'$.
--
--   4. **Every line occurs.** For every line $L\subseteq\mathbb F_p^2$ there is $M$ in the double coset with $\operatorname{im}\bar M=L$.
--
--   Hence the double coset is the disjoint union of exactly $p+1$ right cosets $MU$, one for each line of $\mathbb F_p^2$. The paper uses this decomposition to identify the $p+1$ neighbor rules with the branches of the Hecke correspondence $T_P$.
--
--   **Formalization Note** $\mathbb Z_p$ is `ℤ_[p]`, reduction is `PadicInt.toZMod`, and the column space is the range of the linear map `Matrix.toLin'`. Lines are submodules of `Fin 2 → ZMod p` of `finrank` one; membership in $U$ is invertibility of the determinant.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 4, proof of Proposition 4.2: 'Put U = GL2(O_{F,P}). The local neighbor matrices form the double coset U diag(π, 1)U = ⊔_{j=1}^{p+1} (x_j)_P U inside GL2(F_P). ... Their distinctness is the distinctness of the norm-P right ideals in Lemma 4.1.'

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RamanujanLiftTower136.Tower
theorem hecke_double_coset_lines :
    ∀ (p : ℕ) [Fact p.Prime],
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) ↔
      ∃ A B : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit A.det ∧ IsUnit B.det ∧
        M = A * !![(p : ℤ_[p]), 0; 0, 1] * B) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) →
      Module.finrank (ZMod p) (LinearMap.range (Matrix.toLin' (M.map PadicInt.toZMod))) = 1) ∧
    (∀ M M' : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) → (∃ u : ℤ_[p], IsUnit u ∧ M'.det = p * u) →
      ((∃ U : Matrix (Fin 2) (Fin 2) ℤ_[p], IsUnit U.det ∧ M' = M * U) ↔
        LinearMap.range (Matrix.toLin' (M.map PadicInt.toZMod)) = LinearMap.range (Matrix.toLin' (M'.map PadicInt.toZMod)))) ∧
    (∀ L : Submodule (ZMod p) (Fin 2 → ZMod p), Module.finrank (ZMod p) L = 1 →
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[p], (∃ u : ℤ_[p], IsUnit u ∧ M.det = p * u) ∧ LinearMap.range (Matrix.toLin' (M.map PadicInt.toZMod)) = L) := by sorry
end RamanujanLiftTower136.Tower
