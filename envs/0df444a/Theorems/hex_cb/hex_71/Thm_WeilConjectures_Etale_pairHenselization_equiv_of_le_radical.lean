-- Prove2me | Theorems.hex_cb.hex_71.Thm_WeilConjectures_Etale_pairHenselization_equiv_of_le_radical
-- name    : WeilConjectures.Etale.pairHenselization_equiv_of_le_radical
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:31.632316+00:00
-- url     : https://prove2.me/theorems/cb719012-b42f-57ae-8133-ac5680f073ad
-- title:
--   Henselizations along ideals with the same radical agree
-- statement:
--   If $I_1\subseteq I_2\subseteq\sqrt{I_1}$, then the henselizations of the pairs $(R,I_1)$ and $(R,I_2)$ are isomorphic rings.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Section 12 (Henselization of pairs), Lemma 12.1 (tag 0A02), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.pairHenselization_equiv_of_le_radical {R : Type} [CommRing R] (I₁ I₂ : Ideal R)
    (h₁₂ : I₁ ≤ I₂) (h₂₁ : I₂ ≤ I₁.radical) :
    Nonempty (WeilConjectures.Etale.Henselization.pairHenselization I₁ ≃+*
      WeilConjectures.Etale.Henselization.pairHenselization I₂) := by sorry
