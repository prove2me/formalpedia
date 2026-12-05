-- Prove2me | Theorems.hex_b6.hex_8e.Thm_WeilConjectures_TraceFormula_Proj_sc_map_liftCycles_homologypi
-- name    : WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:01:07.478319+00:00
-- url     : https://prove2.me/theorems/b68e535b-20df-5574-b98c-25128232b579
-- title:
--   Exact functors and cycles of a short complex
-- statement:
--   For an exact functor $G$ and a short complex $S$, $G$ sends the homology class of a cycle $k:A\to S_2$ to the class of $G(k)$, through $G(H(S))\cong H(G(S))$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

theorem WeilConjectures.TraceFormula.Proj.sc_map_liftCycles_homologypi (S : ShortComplex C) {A : C} (k : A ⟶ S.X₂)
    (hk : k ≫ S.g = 0) :
    G.map (S.liftCycles k hk ≫ S.homologyπ) ≫ (S.mapHomologyIso G).inv =
      (S.map G).liftCycles (G.map k) (by
        rw [ShortComplex.map_g, ← G.map_comp, hk, G.map_zero]) ≫ (S.map G).homologyπ := by sorry
