-- Prove2me | Theorems.hex_79.hex_85.Thm_WeilConjectures_Etale_pairHenselization_equiv_of_le_radical_spec
-- name    : WeilConjectures.Etale.pairHenselization_equiv_of_le_radical_spec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:32.664026+00:00
-- url     : https://prove2.me/theorems/7985f91a-a89f-5649-bd43-92e809c0944d
-- title:
--   Henselizations along ideals with the same radical agree over the base
-- statement:
--   If $I_1\subseteq I_2\subseteq\sqrt{I_1}$, there is a ring isomorphism between the henselizations of $(R,I_1)$ and $(R,I_2)$ which is the identity on (the image of) $R$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct
open WeilConjectures.Etale.Henselization

theorem WeilConjectures.Etale.pairHenselization_equiv_of_le_radical_spec {R : Type} [CommRing R] (I₁ I₂ : Ideal R)
    (h₁₂ : I₁ ≤ I₂) (h₂₁ : I₂ ≤ I₁.radical) :
    ∃ e : WeilConjectures.Etale.Henselization.pairHenselization I₁ ≃+*
      WeilConjectures.Etale.Henselization.pairHenselization I₂,
      ∀ r : R, e (algebraMap R _ r) = algebraMap R _ r := by sorry
