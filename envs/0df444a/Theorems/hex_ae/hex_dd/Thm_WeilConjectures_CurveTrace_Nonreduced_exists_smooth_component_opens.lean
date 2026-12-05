-- Prove2me | Theorems.hex_ae.hex_dd.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_smooth_component_opens
-- name    : WeilConjectures.CurveTrace.Nonreduced.exists_smooth_component_opens
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:41.703734+00:00
-- url     : https://prove2.me/theorems/aedd65bd-1648-574a-830d-1fcfc8e597ef
-- title:
--   Nonempty opens in each component of a curve with smooth irreducible reduction
-- statement:
--   Let $k$ be algebraically closed, $j:X\to Q$ an open immersion of dense image, $q:Q\to\operatorname{Spec}k$ proper, $qj$ flat, of finite presentation, quasi-compact and of relative dimension $1$, with finitely many components. Then $\dim Q\le1$ and for each irreducible component $i$ there is a nonempty irreducible open $U_i\subset i$ whose reduction is irreducible and smooth of relative dimension $1$ over $k$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 33.25.7 (tag 056V), p. 47; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 1.1.4–1.1.5, pp. 307–309. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_9b.Def_AlgebraicGeometry_Scheme_Hom_EventualRelativeDimension
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.exists_smooth_component_opens {k : Type} [Field k] [IsAlgClosed k] {X Q : Scheme.{0}}
    (j : X ⟶ Q) [IsOpenImmersion j] (q : Q ⟶ Spec (.of k)) [IsProper q] (hdense : DenseRange j)
    [Flat (j ≫ q)] [LocallyOfFinitePresentation (j ≫ q)] [QuasiCompact (j ≫ q)]
    (hCurve : (j ≫ q).HasRelativeDimension 1) [Fintype (irreducibleComponents X)] :
    topologicalKrullDim Q ≤ 1 ∧ ∃ U : irreducibleComponents X → X.Opens,
      (∀ i, (U i : Set X).Nonempty) ∧ (∀ i, (U i : Set X) ⊆ (i : Set X)) ∧
      (∀ i, IrreducibleSpace (U i).toScheme) ∧ (∀ i, IrreducibleSpace (reducedOpen ((U i).ι ≫ j))) ∧
      (∀ i, SmoothOfRelativeDimension 1 (reducedOpenMap ((U i).ι ≫ j) ≫ reductionInclusion Q ≫ q)) := by sorry
