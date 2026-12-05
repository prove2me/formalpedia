-- Prove2me | Theorems.hex_76.hex_06.Thm_WeilConjectures_Etale_RfShriek_topologicalKrullDim_le_of_isIntegralHom
-- name    : WeilConjectures.Etale.RfShriek.topologicalKrullDim_le_of_isIntegralHom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:20.746766+00:00
-- url     : https://prove2.me/theorems/7606f931-3ea6-5bba-9af1-fb4337be2e50
-- title:
--   An integral morphism does not raise dimension
-- statement:
--   For an integral morphism $g:Y\to X$ (universe $0$), $\dim Y\le\dim X$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.topologicalKrullDim_le_of_isIntegralHom {X Y : Scheme.{0}} (g : Y ⟶ X) [IsIntegralHom g] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by sorry
