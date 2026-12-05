-- Prove2me | Theorems.hex_98.hex_be.Thm_WeilConjectures_Etale_TraceFlat_flat_lfp_of_piece_in_open
-- name    : WeilConjectures.Etale.TraceFlat.flat_lfp_of_piece_in_open
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:19.250569+00:00
-- url     : https://prove2.me/theorems/98bea396-9db9-5b92-a743-bff2e413f08b
-- title:
--   Pieces of a base change lying in a flat open are flat
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ with $p\circ j$ flat of finite presentation, $v:T\to Y$ and $i:D\to T\times_YP$ an open immersion whose image lies over $j(U)$ (universe $0$). Then $D\to T$ is flat and of finite presentation.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.flat_lfp_of_piece_in_open {U P Y T D : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Y) [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : T ⟶ Y) (i : D ⟶ pullback v p) [IsOpenImmersion i]
    (h : Set.range (i ≫ pullback.snd v p) ⊆ Set.range j) :
    Flat (i ≫ pullback.fst v p) ∧ LocallyOfFinitePresentation (i ≫ pullback.fst v p) := by sorry
