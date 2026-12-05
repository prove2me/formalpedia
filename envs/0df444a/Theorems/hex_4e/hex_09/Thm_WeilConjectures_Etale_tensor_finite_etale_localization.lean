-- Prove2me | Theorems.hex_4e.hex_09.Thm_WeilConjectures_Etale_tensor_finite_etale_localization
-- name    : WeilConjectures.Etale.tensor_finite_etale_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:33.938005+00:00
-- url     : https://prove2.me/theorems/4e09366c-61a4-56bf-a15e-80c223978219
-- title:
--   Base change of a finite étale algebra over a localization
-- statement:
--   Let $B_F=S^{-1}H$, $E$ finite étale over $B_F$ and $H\to B_2$. Then $B_2\otimes_HE$ is finite étale over $B_2\otimes_HB_F$, which is the localization of $B_2$ at the image of $S$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct nonZeroDivisors

theorem WeilConjectures.Etale.tensor_finite_etale_localization (H B₂ BF E : Type) [CommRing H] [CommRing B₂]
    [CommRing BF] [CommRing E] [Algebra H B₂] [Algebra H BF] [Algebra BF E] [Algebra H E]
    [IsScalarTower H BF E] [Module.Finite BF E] [Algebra.Etale BF E] (S : Submonoid H)
    [IsLocalization S BF] :
    ∃ (_ : Algebra (B₂ ⊗[H] BF) (B₂ ⊗[H] E)) (_ : IsScalarTower B₂ (B₂ ⊗[H] BF) (B₂ ⊗[H] E)),
      Module.Finite (B₂ ⊗[H] BF) (B₂ ⊗[H] E) ∧ Algebra.Etale (B₂ ⊗[H] BF) (B₂ ⊗[H] E) ∧
      IsLocalization (Algebra.algebraMapSubmonoid B₂ S) (B₂ ⊗[H] BF) := by sorry
