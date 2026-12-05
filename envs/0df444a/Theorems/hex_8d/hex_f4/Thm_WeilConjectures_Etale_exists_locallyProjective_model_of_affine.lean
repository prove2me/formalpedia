-- Prove2me | Theorems.hex_8d.hex_f4.Thm_WeilConjectures_Etale_exists_locallyProjective_model_of_affine
-- name    : WeilConjectures.Etale.exists_locallyProjective_model_of_affine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:00.820187+00:00
-- url     : https://prove2.me/theorems/8df42438-af14-5720-a43a-564a28a75a06
-- title:
--   A morphism from an affine scheme of finite type to an affine base has a locally projective model
-- statement:
--   Let $K$ be a field, $A$ a finitely generated $K$-algebra, $X$ affine and Noetherian and $g:X\to\operatorname{Spec}A$ locally of finite type. Then $g$ has a model $c$ (open immersion followed by a proper map) with $c.p$ locally projective over $K$ (close $X$ in $\mathbb A^N_A\subset\mathbb P^N_A$).
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.6.3 (tag 01R8), p. 10, and Lemma 29.7.7 (tag 01RG), p. 13; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Theorem 2.14 and its proof, pp. 363–367. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.exists_locallyProjective_model_of_affine (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {X : Scheme.{0}} [IsAffine X] [TopologicalSpace.NoetherianSpace X]
    (g : X ⟶ Spec (.of A)) [LocallyOfFiniteType g] :
    ∃ c : Model g, LocallyProjective K c.p := by sorry
