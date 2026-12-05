-- Prove2me | Theorems.hex_b0.hex_12.Thm_WeilConjectures_Etale_P1_baseChange_isPullback
-- name    : WeilConjectures.Etale.P1_baseChange_isPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:12.814924+00:00
-- url     : https://prove2.me/theorems/b01227ea-7a9f-53a3-b1a3-72d2eedb5561
-- title:
--   The projective line and its affine chart under base change
-- statement:
--   For a ring map $\varphi:B\to B'$ there is $g':\mathbb P^1_{B'}\to\mathbb P^1_B$ such that the squares formed with $\mathbb A^1_{B'}\to\mathbb A^1_B$, the open immersions $\mathbb A^1\to\mathbb P^1$, and the structure maps to $\mathrm{Spec}B'\to\mathrm{Spec}B$ are cartesian.
-- source:
--   Stacks Project, chapter Constructions (chapter PDF compiled 2026-07-14), Definition 27.13.2 (tag 01NF), p. 28 (projective space over a base is the base change of $\mathbf P^n_{\mathbf Z}$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine

theorem WeilConjectures.Etale.P1_baseChange_isPullback {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') :
    ∃ g' : P1 B' ⟶ P1 B,
      IsPullback (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))) (P1.ιU B') (P1.ιU B) g' ∧
      IsPullback g' (P1.π B') (P1.π B) (Spec.map (CommRingCat.ofHom φ)) := by sorry
