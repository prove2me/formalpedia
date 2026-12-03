-- Prove2me | Theorems.hex_6f.hex_b5.Thm_P2M_LateralTheory_E_ChasePf_pp2__0c4e3cb9b926
-- name    : P2M_LateralTheory_E_ChasePf_pp2__0c4e3cb9b926
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:05:37.354986+00:00
-- url     : https://prove2.me/theorems/6fb5ea57-94f6-5fec-9773-77be05033afe
-- title:
--   P2 M Lateral Theory E Chase Pf pp2  0c4e3cb9b926: P2 M Lateral Theory E Chase Pf pp2  0c4e3cb9b926
-- statement:
--   The P2 M Lateral Theory E Chase Pf pp2  0c4e3cb9b926 construction uses the P2 M Lateral Theory E Chase Pf pp2  0c4e3cb9b926 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L87-L90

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

theorem P2M_LateralTheory_E_ChasePf_pp2__0c4e3cb9b926 {R : Type} [CommRing R] {F : Shv R} {n : ℤ} {A B E B' : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ E}
    {f' : A ⟶ B'} {g' : B' ⟶ E} (h : f ≫ g = f' ≫ g') (y : H R (sch.obj E) F n) :
    pull R (sch.map f) F n (pull R (sch.map g) F n y) = pull R (sch.map f') F n (pull R (sch.map g') F n y) := by sorry

alias «LateralTheory».«E».«ChasePf».«pp2'» := P2M_LateralTheory_E_ChasePf_pp2__0c4e3cb9b926
