-- Prove2me | Theorems.hex_8b.hex_88.Thm_WeilConjectures_CurveTrace_Nonreduced_exists_dense_open_avoiding_component_bad_loci
-- name    : WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_avoiding_component_bad_loci
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:30.730584+00:00
-- url     : https://prove2.me/theorems/8b888336-5ae1-5be7-9788-03cd7218f0ba
-- title:
--   A dense open subset where each point lies in the image of a single normalized component and avoids given closed sets
-- statement:
--   Let $N$ be normalized components for $(j,p)$ with $j$ of dense image, and for each component $i$ a closed set $B_i\subset P_{\mathrm{red}}$ contained in the image of $N_i$ and not containing the image of the generic point of $N_i$. There is a dense open $U\subset P_{\mathrm{red}}$ such that each $y\in U$ lies in the image of exactly one $N_i$ and in no $B_i$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.52.6 (tag 0BAJ), p. 131, and Lemma 29.55.5 (tag 035Q), p. 143. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_f8.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveCompactTrace

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem WeilConjectures.CurveTrace.Nonreduced.exists_dense_open_avoiding_component_bad_loci
    {k : Type} [Field k] {X P : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j]
    {p : P ⟶ Spec (.of k)} (N : NormalizedComponents j p)
    [Fintype (irreducibleComponents X)] (hDense : DenseRange j)
    (B : irreducibleComponents X → Set (reduction P))
    (hc : ∀ i, IsClosed (B i)) (hr : ∀ i, B i ⊆ Set.range (N.map i))
    (hg : ∀ i, letI : IsIntegral (N.curve i) := N.integral i
      N.map i (genericPoint (N.curve i)) ∉ B i) :
    ∃ U : (reduction P).Opens, Dense (U : Set (reduction P)) ∧
      (∀ y ∈ U, ∃! i : irreducibleComponents X, y ∈ Set.range (N.map i)) ∧
      ∀ y ∈ U, ∀ i, y ∉ B i := by sorry
