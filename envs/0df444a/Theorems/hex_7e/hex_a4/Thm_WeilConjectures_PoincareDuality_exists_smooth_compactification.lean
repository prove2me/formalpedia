-- Prove2me | Theorems.hex_7e.hex_a4.Thm_WeilConjectures_PoincareDuality_exists_smooth_compactification
-- name    : WeilConjectures.PoincareDuality.exists_smooth_compactification
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:28.13108+00:00
-- url     : https://prove2.me/theorems/7ea49f26-8248-5d0a-8f95-556f335b4050
-- title:
--   Smooth compactification of a curve
-- statement:
--   A smooth separated irreducible curve $W$ of finite type over an algebraically closed field $K$ is a dense open, with finite complement, of a smooth proper integral curve over $K$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.PoincareDuality.exists_smooth_compactification {K : Type} [Field K] [IsAlgClosed K]
    {W : Scheme.{0}} (w : W ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 w] [IsSeparated w]
    [LocallyOfFiniteType w] [QuasiCompact w] [IrreducibleSpace W] :
    ∃ (C : Scheme.{0}) (c : C ⟶ Spec (.of K)) (_ : IsProper c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : IsIntegral C) (ι : W ⟶ C) (_ : IsOpenImmersion ι),
      ι ≫ c = w ∧ (Set.range ι.base)ᶜ.Finite := by sorry
