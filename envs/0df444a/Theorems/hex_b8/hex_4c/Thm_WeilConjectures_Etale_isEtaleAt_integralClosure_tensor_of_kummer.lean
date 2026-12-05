-- Prove2me | Theorems.hex_b8.hex_4c.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_tensor_of_kummer
-- name    : WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_kummer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:04.830669+00:00
-- url     : https://prove2.me/theorems/b84cc8cf-a582-51b7-8d8a-1e9ff6c582b4
-- title:
--   Étaleness of the normalization above a height one prime after a Kummer base change
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed henselian local domain, $\mathfrak p$ a prime, $\pi\in\mathfrak p$ is nonzero with $\mathfrak pA_{\mathfrak p}=\pi A_{\mathfrak p}$, $n$ invertible in $A$, $R$ the localization of $A\{t\}$ at the image of $A\setminus\mathfrak p$, $\varpi$ the image of $\pi$ in $R$, $R_1=R[x]/(x^n-\varpi)$, and $E$ a domain finite étale over $R[1/\varpi]$ whose fraction field is Galois over $\operatorname{Frac}R$ with group of order $n$. Let $B_2$ be an $A\{t\}$-algebra whose localization $T$ at the image of $A\setminus\mathfrak p$ is étale over $R_1$ compatibly. Then the integral closure of $B_2$ in $B_2\otimes_{A\{t\}}E$ is étale over $B_2$ at every prime disjoint from the image of $A\setminus\mathfrak p$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.isEtaleAt_integralClosure_tensor_of_kummer
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime] (π : A) (hπ0 : π ≠ 0) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π}) (n : ℕ) (hn : IsUnit (n : A))
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R]
    (ϖ : R) (hϖ : ϖ = algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π))
    (f : R[X]) (hf : f = X ^ n - C ϖ)
    (Rπ E K L G : Type) [CommRing Rπ] [Algebra R Rπ] [IsLocalization.Away ϖ Rπ]
    [CommRing E] [IsDomain E] [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E]
    [Module.Finite Rπ E] [Algebra.Etale Rπ E]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra E L] [IsFractionRing E L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R E L]
    [Group G] [Finite G] [MulSemiringAction G L] [IsGaloisGroup G K L] (hG : Nat.card G = n)
    [Algebra (THens A (maximalIdeal A)) E] [IsScalarTower (THens A (maximalIdeal A)) R E]
    (B₂ : Type) [CommRing B₂] [Algebra (THens A (maximalIdeal A)) B₂]
    (T : Type) [CommRing T] [Algebra B₂ T]
    [IsLocalization ((p.primeCompl.map (tBase A (maximalIdeal A))).map
      (algebraMap (THens A (maximalIdeal A)) B₂)) T]
    [Algebra (THens A (maximalIdeal A)) T] [IsScalarTower (THens A (maximalIdeal A)) B₂ T]
    [Algebra R T] [IsScalarTower (THens A (maximalIdeal A)) R T]
    [Algebra (AdjoinRoot f) T] [IsScalarTower R (AdjoinRoot f) T] [Algebra.Etale (AdjoinRoot f) T]
    (Q : Ideal (integralClosure B₂ (B₂ ⊗[THens A (maximalIdeal A)] E))) [Q.IsPrime]
    (hQ : Disjoint (Q : Set (integralClosure B₂ (B₂ ⊗[THens A (maximalIdeal A)] E)))
      ((Algebra.algebraMapSubmonoid (integralClosure B₂ (B₂ ⊗[THens A (maximalIdeal A)] E))
        ((p.primeCompl.map (tBase A (maximalIdeal A))).map
          (algebraMap (THens A (maximalIdeal A)) B₂)) : Set _))) :
    Algebra.IsEtaleAt B₂ Q := by sorry
