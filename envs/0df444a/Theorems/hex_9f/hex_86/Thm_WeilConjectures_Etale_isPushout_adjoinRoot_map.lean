-- Prove2me | Theorems.hex_9f.hex_86.Thm_WeilConjectures_Etale_isPushout_adjoinRoot_map
-- name    : WeilConjectures.Etale.isPushout_adjoinRoot_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:44.05469+00:00
-- url     : https://prove2.me/theorems/9f86e1bc-56ba-547a-93d6-6fa34e673d50
-- title:
--   Adjoining a root commutes with base change
-- statement:
--   For $O\to R$ and $g\in O[X]$ with image $q$ in $R[X]$, $R[X]/(q)$ is the pushout $R\otimes_OO[X]/(g)$ (with the induced map $O[X]/(g)\to R[X]/(q)$).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.isPushout_adjoinRoot_map (O R : Type) [CommRing O] [CommRing R] [Algebra O R]
    (g : O[X]) (q : R[X]) (hq : g.map (algebraMap O R) = q) :
    letI := (AdjoinRoot.map (algebraMap O R) g q (hq ▸ dvd_rfl)).toAlgebra
    ∃ (_ : IsScalarTower O (AdjoinRoot g) (AdjoinRoot q)),
      Algebra.IsPushout O (AdjoinRoot g) R (AdjoinRoot q) := by sorry
