-- Prove2me | Theorems.hex_9e.hex_9c.Thm_LateralTheory_E_DiscLvlPf_pr_comm
-- name    : LateralTheory.E.DiscLvlPf.pr_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:47.645881+00:00
-- url     : https://prove2.me/theorems/9e9cc4fe-ea12-59e2-8c79-31c7f5c3c72f
-- title:
--   Disc Lvl Pf: pr comm
-- statement:
--   The Disc Lvl Pf construction uses the pr comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiscLvlPf.lean#L53-L56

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

theorem LateralTheory.E.DiscLvlPf.pr_comm {P Q : PSh} (h : P ⟶ Q) :
    (chains R).map (disc.map h) ≫ pr R Q = pr R P ≫ (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map h) := by sorry
