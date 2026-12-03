-- Prove2me | Theorems.hex_6e.hex_e3.Thm_P2M_LateralTheory_E_ChasePf_pp3__f409d305502a
-- name    : P2M_LateralTheory_E_ChasePf_pp3__f409d305502a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:05:36.693916+00:00
-- url     : https://prove2.me/theorems/6ee3dcea-1059-5e0e-b8c7-45f7c8d91c93
-- title:
--   P2 M Lateral Theory E Chase Pf pp3  f409d305502a: P2 M Lateral Theory E Chase Pf pp3  f409d305502a
-- statement:
--   The P2 M Lateral Theory E Chase Pf pp3  f409d305502a construction uses the P2 M Lateral Theory E Chase Pf pp3  f409d305502a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChasePf.lean#L76-L80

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

theorem P2M_LateralTheory_E_ChasePf_pp3__f409d305502a {R : Type} [CommRing R] {F : Shv R} {n : ℤ} {A B C E B' C' : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ C}
    {k : C ⟶ E} {f' : A ⟶ B'} {g' : B' ⟶ C'} {k' : C' ⟶ E} (h : f ≫ g ≫ k = f' ≫ g' ≫ k') (y : H R (sch.obj E) F n) :
    pull R (sch.map f) F n (pull R (sch.map g) F n (pull R (sch.map k) F n y)) =
      pull R (sch.map f') F n (pull R (sch.map g') F n (pull R (sch.map k') F n y)) := by sorry

alias «LateralTheory».«E».«ChasePf».«pp3'» := P2M_LateralTheory_E_ChasePf_pp3__f409d305502a
