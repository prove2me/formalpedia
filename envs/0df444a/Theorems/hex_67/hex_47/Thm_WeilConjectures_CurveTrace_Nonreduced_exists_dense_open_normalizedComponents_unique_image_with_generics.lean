-- Prove2me | Theorems.hex_67.hex_47.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_dense_open_normalizedComponents_unique_image_with_generics
-- name    : WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_normalizedComponents_unique_image_with_generics
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:31.524592+00:00
-- url     : https://prove2.me/theorems/67478733-0fe8-5c1e-ae10-4599a6906ffe
-- title:
--   A dense open subset containing the generic images where each point lies in the image of a single component
-- statement:
--   Same as `exists_dense_open_normalizedComponents_unique_image`, with in addition the image of the generic point of each $N_i$ lying in $U$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.52.6 (tag 0BAJ), p. 131, and Lemma 29.55.5 (tag 035Q), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_normalizedComponents_unique_image_with_generics
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j]
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j) :
    ∃ U : (reduction P).Opens, Dense (U : Set (reduction P)) ∧
      (∀ i, letI : IsIntegral (N.curve i) := N.integral i
        N.map i (genericPoint (N.curve i)) ∈ U) ∧
      ∀ y ∈ U, ∃! i : irreducibleComponents X, y ∈ Set.range (N.map i) := by sorry
