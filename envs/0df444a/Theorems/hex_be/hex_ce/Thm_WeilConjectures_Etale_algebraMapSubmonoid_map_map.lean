-- Prove2me | Theorems.hex_be.hex_ce.Thm_WeilConjectures_Etale_algebraMapSubmonoid_map_map
-- name    : WeilConjectures.Etale.algebraMapSubmonoid_map_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:29.676605+00:00
-- url     : https://prove2.me/theorems/beceb4fb-354a-5add-8a86-2633b8d7e845
-- title:
--   Images of a submonoid under composed maps
-- statement:
--   For $g:A\to H$, $H\to B_2\to C$ and $\varphi:A\to B_2$ with $\varphi=(H\to B_2)\circ g$, the image in $C$ of the image in $B_2$ of $g(p)$ equals the image of $p$ under $A\to B_2\to C$, for a submonoid $p\subseteq A$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct nonZeroDivisors

theorem WeilConjectures.Etale.algebraMapSubmonoid_map_map {A H B₂ C : Type} [CommRing A] [CommRing H] [CommRing B₂]
    [CommRing C] [Algebra H B₂] [Algebra B₂ C] (g : A →+* H) (φ : A →+* B₂)
    (hφ : ∀ a, algebraMap H B₂ (g a) = φ a) (p : Submonoid A) :
    Algebra.algebraMapSubmonoid C ((p.map g).map (algebraMap H B₂)) =
      p.map ((algebraMap B₂ C).comp φ) := by sorry
