-- Prove2me | Theorems.hex_83.hex_d9.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_res
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.map_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:39:11.073207+00:00
-- url     : https://prove2.me/theorems/83d9f7eb-1184-5191-ad19-344b5b91e3e4
-- title:
--   Step Pf: map res
-- statement:
--   The Step Pf construction uses the map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L29-L32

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.map_res {F G : Shv R} (φ : F ⟶ G) {A B : Scheme.{0}} (f : A ⟶ B) (x : Sec F B) :
    Sec.map φ (Sec.res f x) = Sec.res f (Sec.map φ x) := by sorry
