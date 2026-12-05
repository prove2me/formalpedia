-- Prove2me | Theorems.hex_4a.hex_db.Thm_WeilConjectures_Etale_TraceFlat_exists_singleton_fibre_open
-- name    : WeilConjectures.Etale.TraceFlat.exists_singleton_fibre_open
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:14.34115+00:00
-- url     : https://prove2.me/theorems/4adb8501-5108-5948-a4e7-002a9b5dd99f
-- title:
--   Points of a finite geometric fibre are open
-- statement:
--   For $f:X\to Y$ finite, $s:\operatorname{Spec}K\to Y$ and a fibre point $t$ (universe $0$), there is an open immersion into $X\times_Y\operatorname{Spec}K$ whose image is the single point defined by $t$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)
variable [IsFinite f] [IsAlgClosed K]
omit [IsAlgClosed K]

theorem WeilConjectures.Etale.TraceFlat.exists_singleton_fibre_open (t : FibPt f s) :
    ∃ (P : Scheme.{0}) (i : P ⟶ pullback s f), IsOpenImmersion i ∧
      Set.range i = {geometricLift f s t default} := by sorry
