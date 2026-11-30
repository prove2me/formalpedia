-- Prove2me | Theorems.hex_d3.hex_f1.Thm_LateralTheory_E_DiscLvlPf_sec_comm
-- name    : LateralTheory.E.DiscLvlPf.sec_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:52.761121+00:00
-- url     : https://prove2.me/theorems/d3f1529b-19b4-5229-8d22-70ced4ffc4cd
-- title:
--   Disc Lvl Pf: sec comm
-- statement:
--   The Disc Lvl Pf construction uses the sec comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L58-L64

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_d7.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_DiscLvlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DiscLvlPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.DiscLvlPf.sec_comm {P Q : PSh} (h : P ⟶ Q) :
    (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map h) ≫ sec R Q = sec R P ≫ (chains R).map (disc.map h) := by sorry
