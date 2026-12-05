-- Prove2me | Theorems.hex_4a.hex_e8.Thm_WeilConjectures_Etale_isLocalization_adjoinRoot_map
-- name    : WeilConjectures.Etale.isLocalization_adjoinRoot_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:34.254548+00:00
-- url     : https://prove2.me/theorems/4ae873b2-703e-5b14-a585-f03b1248aaf3
-- title:
--   Adjoining a root commutes with localization
-- statement:
--   For a monic $p\in R[X]$ and a localization $R_M$ of $R$, $R_M[X]/(p)$ is the localization of $R[X]/(p)$ at the image of $M$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open Polynomial

theorem WeilConjectures.Etale.isLocalization_adjoinRoot_map {R Rₘ : Type*} [CommRing R] [CommRing Rₘ] [Algebra R Rₘ]
    (M : Submonoid R) [IsLocalization M Rₘ] (p : R[X]) (hp : p.Monic)
    [Algebra (AdjoinRoot p) (AdjoinRoot (p.map (algebraMap R Rₘ)))]
    (halg : algebraMap (AdjoinRoot p) (AdjoinRoot (p.map (algebraMap R Rₘ))) =
      AdjoinRoot.map (algebraMap R Rₘ) p (p.map (algebraMap R Rₘ)) dvd_rfl) :
    IsLocalization (Algebra.algebraMapSubmonoid (AdjoinRoot p) M)
      (AdjoinRoot (p.map (algebraMap R Rₘ))) := by sorry
