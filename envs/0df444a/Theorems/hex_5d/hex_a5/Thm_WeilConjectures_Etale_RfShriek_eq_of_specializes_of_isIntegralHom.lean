-- Prove2me | Theorems.hex_5d.hex_a5.Thm_WeilConjectures_Etale_RfShriek_eq_of_specializes_of_isIntegralHom
-- name    : WeilConjectures.Etale.RfShriek.eq_of_specializes_of_isIntegralHom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:18.869126+00:00
-- url     : https://prove2.me/theorems/5da52132-763f-5250-9bbb-4f40d90e8dac
-- title:
--   Integral morphisms have no specializations within fibres
-- statement:
--   For an integral morphism $g:Y\to X$ (universe $0$) and $y_1\rightsquigarrow y_2$ in $Y$ with $g(y_1)=g(y_2)$, $y_1=y_2$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.20 (tag 00GT): incomparability for integral ring maps, p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.RfShriek.eq_of_specializes_of_isIntegralHom {X Y : Scheme.{0}} (g : Y ⟶ X) [IsIntegralHom g]
    {y1 y2 : Y} (h : y1 ⤳ y2) (he : g y1 = g y2) : y1 = y2 := by sorry
