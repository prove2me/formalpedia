-- Prove2me | Theorems.hex_b3.hex_63.Thm_P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_comp__9ee2992a11e1
-- name    : P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_comp__9ee2992a11e1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:40:59.076618+00:00
-- url     : https://prove2.me/theorems/b363b026-e942-5051-8cc5-e0726278e9e6
-- title:
--   P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map comp  9ee2992a11e1: P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map comp  9ee2992a11e1
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map comp  9ee2992a11e1 construction uses the P2 M Lateral Theory Cohomological Purity Cl Flq Step Pf map comp  9ee2992a11e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L26-L27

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

theorem P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_comp__9ee2992a11e1 {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {A : Scheme.{0}} (x : Sec F A) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Cl».«Flq».«StepPf».«map_comp'» := P2M_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_map_comp__9ee2992a11e1
