-- Prove2me | Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
-- name    : WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:29:19.064698+00:00
-- url     : https://prove2.me/theorems/d3dea752-acbf-5476-ba26-4968c16ea84e
-- title:
--   Closed subschemes of a projective bundle are locally projective
-- statement:
--   Let $K$ be a field, $g:X\to\operatorname{Spec}K$ locally of finite type, $N\in\mathbb N$ and $c:X'\to\mathbb P^N_K\times_KX$ a closed immersion. Then the composite $X'\to\mathbb P^N_K\times_KX\to X$ is locally projective over $K$ (`LocallyProjective K`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace

open WeilConjectures WeilConjectures.TraceFormula
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.TraceFormula.ModEll.PNHc.locallyProjective_of_closed (K : Type) [Field K] {X X' : Scheme.{0}}
    (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g] (N : ℕ)
    (c : X' ⟶ pullback (ProjSpace.π K N) g) [IsClosedImmersion c] :
    LocallyProjective K (c ≫ pullback.snd (ProjSpace.π K N) g) := by sorry
