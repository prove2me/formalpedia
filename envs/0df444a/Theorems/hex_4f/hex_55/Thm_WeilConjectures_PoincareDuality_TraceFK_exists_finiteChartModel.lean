-- Prove2me | Theorems.hex_4f.hex_55.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_finiteChartModel
-- name    : WeilConjectures.PoincareDuality.TraceFK.exists_finiteChartModel
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:33:24.634372+00:00
-- url     : https://prove2.me/theorems/4f551056-0797-5877-86e4-4542975b83b7
-- title:
--   Quasi-finite points have finite charts
-- statement:
--   For $S$ of finite type over $R$ and $S$ quasi-finite over $R$ at $x$, there is $s\notin x$ such that $\operatorname{Spec}S_s\to\operatorname{Spec}R$ has a compactification model which is finite.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.exists_finiteChartModel {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (x : PrimeSpectrum S) [Algebra.QuasiFiniteAt R x.asIdeal] :
    ∃ (s : S), s ∉ x.asIdeal ∧
      ∃ c : Model (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R S))), IsFinite c.p := by sorry
