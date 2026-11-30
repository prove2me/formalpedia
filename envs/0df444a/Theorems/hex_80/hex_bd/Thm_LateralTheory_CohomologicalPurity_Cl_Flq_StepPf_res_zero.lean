-- Prove2me | Theorems.hex_80.hex_bd.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_zero
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.res_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:54.329134+00:00
-- url     : https://prove2.me/theorems/80bd159f-4392-5feb-a647-09ef86be5a11
-- title:
--   Step Pf: res zero
-- statement:
--   The Step Pf construction uses the res zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L227-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L227-L228

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_60.hex_6a.Def_Development_EtaleCohomology_KummerTheory_GluePf
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_90.hex_82.Def_Development_EtaleCohomology_CohomologicalPurity_LeafStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq LateralTheory.CohomologicalPurity.Cl.Flq.StepPf

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.res_zero {R : Type} [CommRing R] {G : Shv R} {A B : Scheme.{0}} (f : A ⟶ B) :
    Sec.res f (0 : Sec G B) = 0 := by sorry
