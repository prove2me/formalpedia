-- Prove2me | Theorems.hex_98.hex_37.Thm_WeilConjectures_Etale_Henselization_henselianRing_of_ringEquiv
-- name    : WeilConjectures.Etale.Henselization.henselianRing_of_ringEquiv
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:01.367188+00:00
-- url     : https://prove2.me/theorems/983721a9-cccf-5c1b-a7fe-17be1ea7d3d0
-- title:
--   Henselian pairs are transported along ring isomorphisms
-- statement:
--   Let $e:R\cong S$ be an isomorphism of commutative rings and $I\subseteq R$ an ideal with $(R,I)$ henselian. Then $(S,e(I)S)$ is henselian.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u

theorem WeilConjectures.Etale.Henselization.henselianRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R}
    [HenselianRing R I] (e : R ≃+* S) : HenselianRing S (I.map e) := by sorry
