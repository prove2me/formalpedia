-- Prove2me | Theorems.hex_96.hex_60.Thm_WeilConjectures_Etale_integralClosure_eq_adjoin_and_etale_kummer
-- name    : WeilConjectures.Etale.integralClosure_eq_adjoin_and_etale_kummer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:15.718317+00:00
-- url     : https://prove2.me/theorems/9660a142-8e80-5ee0-b108-4d4bde8bbe53
-- title:
--   Integral closure in a Kummer extension of a discrete valuation field
-- statement:
--   Let $O$ be a discrete valuation ring with uniformizer $\pi$ and fraction field $K$, $n\neq0$ invertible in $O$, $a_k\in O$ ($k$ in a finite set) with $a_{k_0}=\pi$ and $a_k$ a unit for $k\neq k_0$, and $F_2=K(w_k)$ with $w_k^n=a_k$. Then $O[w_{k_0}]$ is a discrete valuation ring, the integral closure of $O$ in $F_2$ is $O[w_{k_0}][(w_k)_k]$, finite over $O$ and étale over $O[w_{k_0}]$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.2 (tag 09EV), p. 343. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial

theorem WeilConjectures.Etale.integralClosure_eq_adjoin_and_etale_kummer (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (π : O) (hπ : Irreducible π) (n : ℕ) (hn0 : n ≠ 0)
    (hn : IsUnit (n : O)) {κ : Type} [Finite κ] (a : κ → O) (k₀ : κ) (ha₀ : a k₀ = π)
    (ha : ∀ k, k ≠ k₀ → IsUnit (a k)) (K F₂ : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    [Field F₂] [Algebra O F₂] [Algebra K F₂] [IsScalarTower O K F₂] (w : κ → F₂)
    (hw : ∀ k, w k ^ n = algebraMap O F₂ (a k)) (hgen : Algebra.adjoin K (Set.range w) = ⊤) :
    IsDiscreteValuationRing (Algebra.adjoin O {w k₀}) ∧
      (Algebra.adjoin (Algebra.adjoin O {w k₀}) (Set.range w)).restrictScalars O =
        integralClosure O F₂ ∧
      Module.Finite O (integralClosure O F₂) ∧
      Algebra.Etale (Algebra.adjoin O {w k₀}) (Algebra.adjoin (Algebra.adjoin O {w k₀})
        (Set.range w)) := by sorry
