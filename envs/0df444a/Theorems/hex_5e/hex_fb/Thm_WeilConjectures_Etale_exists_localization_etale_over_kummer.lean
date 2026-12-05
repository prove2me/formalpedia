-- Prove2me | Theorems.hex_5e.hex_fb.Thm_WeilConjectures_Etale_exists_localization_etale_over_kummer
-- name    : WeilConjectures.Etale.exists_localization_etale_over_kummer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:30.947312+00:00
-- url     : https://prove2.me/theorems/5efb0732-547e-5e87-b438-240d22b80979
-- title:
--   Above a height one prime, the normalized Kummer extension is étale over the root extension
-- statement:
--   For a ring $A$ with maximal ideal $\mathfrak m_A$, $A\{t\}$ (Lean `THens A (maximalIdeal A)`) is the henselization of the pair $(A[t],\mathfrak m_A[t]+(t))$. Let $A$ be a noetherian integrally closed henselian local domain with fraction field $F$, $\mathfrak p$ a prime with $A_{\mathfrak p}$ a discrete valuation ring with uniformizer $\pi$, $n\neq0$ invertible in $A$, $F_2=F((w_k)_k)$ with $w_k^n=a_k\in A$, $a_{k_0}=\pi$ and $a_k\notin\mathfrak p$ for $k\neq k_0$, and $R$ the localization of $A\{t\}$ at the image of $A\setminus\mathfrak p$, $\varpi$ the image of $\pi$. There is a ring $T$, the localization of $A\{t\}\otimes_A\bar A_2$ ($\bar A_2$ the integral closure of $A$ in $F_2$) at the image of $A\setminus\mathfrak p$, which is étale over $R[x]/(x^n-\varpi)$, compatibly with the maps from $A\{t\}$ and $R$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, 2.3.3, reductions a)–e) in the proof of Proposition 2.3, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.9 (tag 00DD), p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.PoincareDuality.AcycLocal

theorem WeilConjectures.Etale.exists_localization_etale_over_kummer
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] (p : Ideal A) [p.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime p)] (π : A)
    (hπ : Irreducible (algebraMap A (Localization.AtPrime p) π)) (n : ℕ) (hn0 : n ≠ 0)
    (hn : IsUnit (n : A)) (F F₂ : Type) [Field F] [Algebra A F] [IsFractionRing A F] [Field F₂]
    [Algebra F F₂] [Algebra A F₂] [IsScalarTower A F F₂] {κ : Type} [Finite κ] (a : κ → A)
    (k₀ : κ) (ha₀ : a k₀ = π) (ha : ∀ k, k ≠ k₀ → a k ∉ p) (w : κ → F₂)
    (hw : ∀ k, w k ^ n = algebraMap A F₂ (a k)) (hgen : Algebra.adjoin F (Set.range w) = ⊤)
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R] :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∃ (T : Type) (_ : CommRing T)
      (_ : Algebra (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) T)
      (_ : Algebra (THens A (maximalIdeal A)) T)
      (_ : IsScalarTower (THens A (maximalIdeal A))
        (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂) T)
      (_ : Algebra R T) (_ : IsScalarTower (THens A (maximalIdeal A)) R T)
      (_ : Algebra (AdjoinRoot (X ^ n - C (algebraMap (THens A (maximalIdeal A)) R
        (tBase A (maximalIdeal A) π)))) T)
      (_ : IsScalarTower R (AdjoinRoot (X ^ n - C (algebraMap (THens A (maximalIdeal A)) R
        (tBase A (maximalIdeal A) π)))) T),
      IsLocalization ((p.primeCompl.map (tBase A (maximalIdeal A))).map
        (algebraMap (THens A (maximalIdeal A))
          (THens A (maximalIdeal A) ⊗[A] integralClosure A F₂))) T ∧
      Algebra.Etale (AdjoinRoot (X ^ n - C (algebraMap (THens A (maximalIdeal A)) R
        (tBase A (maximalIdeal A) π)))) T := by sorry
