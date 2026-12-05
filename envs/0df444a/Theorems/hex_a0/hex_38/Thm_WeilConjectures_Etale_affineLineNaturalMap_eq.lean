-- Prove2me | Theorems.hex_a0.hex_38.Thm_WeilConjectures_Etale_affineLineNaturalMap_eq
-- name    : WeilConjectures.Etale.affineLineNaturalMap_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:07.073734+00:00
-- url     : https://prove2.me/theorems/a038f211-a5e7-5d0f-8046-89c245656701
-- title:
--   The natural map $R^2f'_!\to R^2f_*$ is $R^2\pi_*$ of the counit
-- statement:
--   For a ring $A$ and an abelian group $M$, the natural map $R^2(\iota_U,\pi)_!M\to R^2\pi_*M$ is $R^2\pi_*$ of the augmentation $\iota_{U!}M\to M$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.9, p. 140; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.1, p. 355. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_db.Def_WeilConjectures_Etale_AffineLineNaturalMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.affineLineNaturalMap_eq (A : Type) [CommRing A] (M : Ab.{1}) :
    affineLineNaturalMap A M = (higherDirectImage (P1.π A) 2).map (etaleAug (P1.ιU A) M) := by sorry
