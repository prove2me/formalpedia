-- Prove2me | Theorems.hex_a6.hex_df.Thm_WeilConjectures_Etale_etale_and_isIntegral_of_isPushout_away
-- name    : WeilConjectures.Etale.etale_and_isIntegral_of_isPushout_away
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:52.149297+00:00
-- url     : https://prove2.me/theorems/a6df8b95-7eb6-5fdc-ac79-49ef6e281d56
-- title:
--   Base change of an integral étale algebra along a root of the inverted element
-- statement:
--   Let $\pi\in R$, $t\in R_1$ with $\pi=t^n$ in $R_1$ ($n>0$), and $E$ étale and integral over $R[1/\pi]$. Then $E_1=R_1\otimes_RE$ is étale and integral over $R_1[1/t]$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.etale_and_isIntegral_of_isPushout_away
    {R Rπ R₁ Rf E E₁ : Type*} [CommRing R] [CommRing Rπ] [CommRing R₁] [CommRing Rf] [CommRing E]
    [CommRing E₁] (π : R) (t : R₁) (n : ℕ) (hn : 0 < n)
    [Algebra R Rπ] [IsLocalization.Away π Rπ] [Algebra R R₁] (hπt : algebraMap R R₁ π = t ^ n)
    [Algebra R₁ Rf] [IsLocalization.Away t Rf] [Algebra R Rf] [IsScalarTower R R₁ Rf]
    [Algebra Rπ Rf] [IsScalarTower R Rπ Rf]
    [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E] [Algebra.Etale Rπ E]
    [Algebra.IsIntegral Rπ E]
    [Algebra R E₁] [Algebra R₁ E₁] [Algebra E E₁] [Algebra Rπ E₁] [Algebra Rf E₁]
    [IsScalarTower R E E₁] [IsScalarTower Rπ E E₁] [IsScalarTower Rπ Rf E₁] [IsScalarTower R R₁ E₁]
    [IsScalarTower R Rf E₁] [IsScalarTower R₁ Rf E₁] [Algebra.IsPushout R E R₁ E₁] :
    Algebra.Etale Rf E₁ ∧ Algebra.IsIntegral Rf E₁ := by sorry
