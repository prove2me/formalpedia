-- Prove2me | Theorems.hex_9e.hex_f5.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_res_comp
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.res_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:01.179512+00:00
-- url     : https://prove2.me/theorems/9ef5229f-b712-4605-bd33-99fc92b6af3a
-- title:
--   Step Pf: res comp
-- statement:
--   The Step Pf construction uses the res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L12-L15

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
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.res_comp {G : Shv R} {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (x : Sec G C) :
    Sec.res (f ≫ g) x = Sec.res f (Sec.res g x) := by sorry
