-- Prove2me | Theorems.hex_a1.hex_20.Thm_WeilConjectures_CurveTrace_Nonreduced_normalizedComponents_with_closed_bad_loci
-- name    : WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_with_closed_bad_loci
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:43.793489+00:00
-- url     : https://prove2.me/theorems/a1205648-7cff-550c-a972-f6dd771c3910
-- title:
--   Normalized components whose non-injectivity loci are closed and avoid the generic points
-- statement:
--   In the setting of `normalizedComponents_exists_of_dense_compactification`, there are normalized components $N$ such that for each component $i$ there is a closed $B\subset P_{\mathrm{red}}$, contained in the image of $N_i$ and not containing the image of the generic point of $N_i$, outside of which every point has at most one preimage in $N_i$ (`FibPt (N.map i) s` is a subsingleton).
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 33.27.1 (tag 0BXR), p. 49; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.52.6 (tag 0BAJ), p. 131. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.normalizedComponents_with_closed_bad_loci
    {k : Type} [Field k] [IsAlgClosed k] {X P : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k)) [IsProper p]
    (hdense : DenseRange j) (hCurve : (j ≫ p).HasRelativeDimension 1) :
    ∃ N : NormalizedComponents j p, ∀ i : irreducibleComponents X,
      ∃ B : Set (reduction P), IsClosed B ∧ B ⊆ Set.range (N.map i) ∧
        (letI : IsIntegral (N.curve i) := N.integral i
         N.map i (genericPoint (N.curve i)) ∉ B) ∧
        ∀ (Ω : Type) [Field Ω] (s : Spec (.of Ω) ⟶ reduction P),
          s default ∉ B → Subsingleton (FibPt (N.map i) s) := by sorry
