-- Prove2me | Theorems.hex_75.hex_2c.Thm_HodgeComputer_strict_of_defect_certificate
-- name    : HodgeComputer.strict_of_defect_certificate
-- status  : Proved
-- author  : @karlmpac
-- created : 2026-12-11T13:27:01.534536+00:00
-- url     : https://prove2.me/theorems/752c338a-5f5f-532c-923c-0807ed9ba556
-- title:
--   Euler normalization: a cleared defect certificate yields a strict certificate
-- statement:
--   Let $n \geq 0$ and let $R = \mathbb{C}[X_0, \dots, X_n]$ be the polynomial ring in $n+1$ variables. Fix a nonzero homogeneous polynomial $F \in R$ of degree $n+1$ and a polynomial $A \in R$. Write
--   $$\mathrm{dir}_P(M) = \sum_{i=0}^{n} \partial_i P \cdot M_i, \qquad \mathrm{div}(M) = \sum_{i=0}^{n} \partial_i M_i, \qquad \mathrm{divnum}_\Delta(M) = \Delta \cdot \mathrm{div}(M) - \mathrm{dir}_\Delta(M)$$ for the directional derivative along a vector field, the divergence, and the numerator of the divergence of $M/\Delta$.
--
--   A **cleared (defect) certificate** for the pair $(F, A)$ is a nonzero homogeneous denominator $\Delta$ of degree $e$, relatively prime to $F$, together with a vector field $M$ with $M_i$ homogeneous of degree $e+1$, satisfying the single cleared equation
--   $$A\,\Delta^2 - \Delta\, \mathrm{dir}_F(M) + F \cdot \mathrm{divnum}_\Delta(M) = 0.$$
--
--   The theorem asserts that such a cleared certificate upgrades to a **strict certificate**: there exists a pair $(\Delta', M')$ with $\Delta' \neq 0$ homogeneous and relatively prime to $F$, each $M'_i$ homogeneous of degree $\deg \Delta' + 1$, satisfying the directional equation $\mathrm{dir}_F(M') = A\,\Delta'$ and the divergence-free condition $\mathrm{divnum}_{\Delta'}(M') = 0$.
--
--   The construction is Euler normalization: set $\Delta' = \Delta^2$ and
--   $$M'_i = M_i\,\Delta - \tfrac{1}{n+1}\, c\, X_i, \qquad c = \mathrm{divnum}_\Delta(M),$$ so that $\Delta' $ is homogeneous of degree $2e$, coprimeness to $F$ is preserved because $R$ is a unique factorization domain, and each $M'_i$ is homogeneous of degree $2e+1$. The directional equation follows from the cleared equation and the Euler relation $\mathrm{dir}_F(X) = \deg(F) \cdot F = (n+1) F$, which absorbs the correction term because the normalization constant is exactly $1/\deg(F)$. The divergence condition follows from the Euler relations for $c$ (degree $2e$) and for $\Delta^2$, together with $\mathrm{div}(X) = n+1$: the two $2e$-graded contributions cancel and the remaining term $\tfrac{n+1}{n+1}\, \Delta^2 c$ matches the scaled defect.
--
--   In the formalization, $R$ is `AmbientPoly n` (= `MvPolynomial (Fin (n+1)) \mathbb{C}`), and `directional`, `divergenceNumerator`, `defect` are the corresponding operations on polynomial maps; the pole parameter of the defect is $q = 1$.
-- source:
--   Euler normalization construction for the hodge.computer certificate theory; general lemma supporting HodgeComputer.EightPlaneConfiguration.exists_strict_certificate

import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

set_option autoImplicit false
open HodgeComputer MvPolynomial

theorem HodgeComputer.strict_of_defect_certificate {n : ℕ} (F A Δ : AmbientPoly n)
    (M : Fin (n + 1) → AmbientPoly n) (e : ℕ)
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous (n + 1)) (hΔ0 : Δ ≠ 0)
    (hΔ : Δ.IsHomogeneous e) (hΔrp : IsRelPrime F Δ)
    (hM : ∀ i, (M i).IsHomogeneous (e + 1))
    (hdef : defect F A Δ 1 M = 0) :
    ∃ (Δ' : AmbientPoly n) (M' : Fin (n + 1) → AmbientPoly n),
      Δ' ≠ 0 ∧ Δ'.IsHomogeneous Δ'.totalDegree ∧ IsRelPrime F Δ' ∧
      (∀ i, (M' i).IsHomogeneous (Δ'.totalDegree + 1)) ∧
      directional F M' = A * Δ' ∧
      divergenceNumerator Δ' M' = 0 := by sorry
