-- Prove2me | Theorems.hex_9a.hex_08.Thm_WeilConjectures_Etale_exists_finite_locallyProjective_model
-- name    : WeilConjectures.Etale.exists_finite_locallyProjective_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:20.062479+00:00
-- url     : https://prove2.me/theorems/9a089e6e-d167-5810-afae-daafde145bc1
-- title:
--   A quasi-finite separated morphism of finite type has a finite locally projective model
-- statement:
--   Let $K$ be a field, $W$ locally of finite type over $K$ and $g:U'\to W$ locally quasi-finite, of finite type, separated and quasi-compact with $U'$ reduced. Then $g$ has a finite model $m$ (open immersion followed by a finite map) with $m.p$ locally projective over $K$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 37.43.1 (tag 03GW), p. 128, and Lemma 37.43.3 (tag 05K0), p. 129; Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.161.8 (tag 032L), p. 442; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)

theorem WeilConjectures.Etale.exists_finite_locallyProjective_model (K : Type) [Field K] {U' W : Scheme.{0}}
    (s : W ⟶ Spec (.of K)) [LocallyOfFiniteType s] (g : U' ⟶ W) [LocallyQuasiFinite g]
    [LocallyOfFiniteType g] [IsSeparated g] [QuasiCompact g] [IsReduced U'] :
    ∃ m : Model g, IsFinite m.p ∧ LocallyProjective K m.p := by sorry
