-- Prove2me | Theorems.hex_54.hex_c5.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_jointly_surjective
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_jointly_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:43.462355+00:00
-- url     : https://prove2.me/theorems/54c5a390-75ad-5b7c-92a2-cd2c2675b7b3
-- title:
--   The normalized components jointly cover the reduction
-- statement:
--   Let $N$ be normalized components for $(j,p)$ with $j$ of dense image (finitely many components). Every point $y$ of $P_{\mathrm{red}}$ is the image of a point of some $N_i$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.55.5 (tag 035Q), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_jointly_surjective
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P}
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j) (y : reduction P) :
    ∃ i, ∃ z : N.curve i, N.map i z = y := by sorry
