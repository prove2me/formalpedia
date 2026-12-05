-- Prove2me | Theorems.hex_73.hex_ec.Thm_WeilConjectures_Etale_etale_connected_isOpenImmersion_of_dim_zero
-- name    : WeilConjectures.Etale.etale_connected_isOpenImmersion_of_dim_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:53.582783+00:00
-- url     : https://prove2.me/theorems/73ec6e28-c34b-5d9f-8c0c-07fbc4d0ff42
-- title:
--   A connected étale scheme over a smooth scheme of dimension zero is an open point
-- statement:
--   Let $K$ be algebraically closed, $f:U\to\operatorname{Spec}K$ smooth of relative dimension $0$ and $a:V\to U$ étale with $V$ connected. Then $a$ is an open immersion and $af$ is an isomorphism.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.37.7 (tag 02GL), p. 79; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 a), p. 358. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.etale_connected_isOpenImmersion_of_dim_zero {K : Type} [Field K] [IsAlgClosed K] {U V : Scheme.{0}}
    (f : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 f] (a : V ⟶ U) [Etale a] [ConnectedSpace V] :
    IsOpenImmersion a ∧ IsIso (a ≫ f) := by sorry
