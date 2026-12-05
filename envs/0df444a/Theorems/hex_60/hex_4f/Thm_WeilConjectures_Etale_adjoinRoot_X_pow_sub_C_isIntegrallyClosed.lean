-- Prove2me | Theorems.hex_60.hex_4f.Thm_WeilConjectures_Etale_adjoinRoot_X_pow_sub_C_isIntegrallyClosed
-- name    : WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isIntegrallyClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:26.977183+00:00
-- url     : https://prove2.me/theorems/604f1600-3494-5d59-b367-771a56b3f317
-- title:
--   $D[x]/(x^n-\varpi)$ is integrally closed
-- statement:
--   Let $D$ be an integrally closed domain, $n$ invertible in $D$, $\varpi\neq0$, and $D_1=D[x]/(x^n-\varpi)$ a domain whose localizations at maximal ideals containing $x$ are regular of dimension $2$. Then $D_1$ is integrally closed.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 157.5 (tag 0567), p. 430. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 163.9 (tag 033C), p. 454. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.adjoinRoot_X_pow_sub_C_isIntegrallyClosed {D : Type} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] (ϖ : D) (n : ℕ) (hn : IsUnit (n : D)) (h0 : ϖ ≠ 0)
    (f : D[X]) (hf : f = X ^ n - C ϖ) [IsDomain (AdjoinRoot f)]
    (hreg : ∀ (m : Ideal (AdjoinRoot f)) [m.IsMaximal], AdjoinRoot.root f ∈ m →
      IsRegularLocalRing (Localization.AtPrime m) ∧ ringKrullDim (Localization.AtPrime m) = 2) :
    IsIntegrallyClosed (AdjoinRoot f) := by sorry
