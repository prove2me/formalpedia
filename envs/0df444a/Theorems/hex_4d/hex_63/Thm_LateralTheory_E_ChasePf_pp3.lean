-- Prove2me | Theorems.hex_4d.hex_63.Thm_LateralTheory_E_ChasePf_pp3
-- name    : LateralTheory.E.ChasePf.pp3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:05:46.49416+00:00
-- url     : https://prove2.me/theorems/4d6390fd-b25b-5e1f-a1e6-e27c23cf739f
-- title:
--   Chase Pf: pp3
-- statement:
--   The Chase Pf construction uses the pp3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L82-L85

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf

theorem LateralTheory.E.ChasePf.pp3 {R : Type} [CommRing R] {F : Shv R} {n : ℤ} {A B C E : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ C}
    {k : C ⟶ E} {l : A ⟶ E} (h : f ≫ g ≫ k = l) (y : H R (sch.obj E) F n) :
    pull R (sch.map f) F n (pull R (sch.map g) F n (pull R (sch.map k) F n y)) = pull R (sch.map l) F n y := by sorry
