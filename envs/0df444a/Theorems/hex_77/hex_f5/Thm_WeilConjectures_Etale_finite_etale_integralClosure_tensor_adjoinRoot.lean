-- Prove2me | Theorems.hex_77.hex_f5.Thm_WeilConjectures_Etale_finite_etale_integralClosure_tensor_adjoinRoot
-- name    : WeilConjectures.Etale.finite_etale_integralClosure_tensor_adjoinRoot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:50.431203+00:00
-- url     : https://prove2.me/theorems/77f58661-2301-5811-8e58-30caa69ca425
-- title:
--   Abhyankar's lemma in the form used: adjoining an n-th root of π makes the normalization étale
-- statement:
--   Let $R$ be a noetherian domain, $\pi\in R$, $n$ invertible in $R$ and $R_1=R[x]/(x^n-\pi)$ an integrally closed domain, regular of dimension $2$ at its maximal ideals containing $x$, with $R_{\mathfrak p}$ a discrete valuation ring with uniformizer $\pi$ at every non-maximal prime $\mathfrak p\ni\pi$. Let $E$ be a domain finite étale over $R[1/\pi]$ whose fraction field is Galois over $\operatorname{Frac}R$ with group of order $n$. Then the integral closure $B_1$ of $R_1$ in $R_1\otimes_RE$ is finite and étale over $R_1$, and $R_1\otimes_RE$ is the localization of $B_1$ at $x$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open Polynomial TensorProduct

theorem WeilConjectures.Etale.finite_etale_integralClosure_tensor_adjoinRoot
    {R Rπ E K L G : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] (π : R) (n : ℕ)
    (hn : IsUnit (n : R)) (p : R[X]) (hp : p = X ^ n - C π)
    [IsDomain (AdjoinRoot p)] [IsIntegrallyClosed (AdjoinRoot p)]
    (hreg : ∀ (m : Ideal (AdjoinRoot p)) [m.IsMaximal], AdjoinRoot.root p ∈ m →
      IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2)
    (hdvr : ∀ (𝔭 : Ideal R) [𝔭.IsPrime], π ∈ 𝔭 → ¬ 𝔭.IsMaximal →
      IsDiscreteValuationRing (Localization.AtPrime 𝔭) ∧
        Irreducible (algebraMap R (Localization.AtPrime 𝔭) π))
    [CommRing Rπ] [Algebra R Rπ] [IsLocalization.Away π Rπ] [CommRing E] [IsDomain E]
    [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E] [Module.Finite Rπ E] [Algebra.Etale Rπ E]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L] (hG : Nat.card G = n) :
    Module.Finite (AdjoinRoot p) (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E)) ∧
      Algebra.Etale (AdjoinRoot p) (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E)) ∧
      IsLocalization.Away (algebraMap (AdjoinRoot p)
        (integralClosure (AdjoinRoot p) (AdjoinRoot p ⊗[R] E)) (AdjoinRoot.root p))
        (AdjoinRoot p ⊗[R] E) := by sorry
