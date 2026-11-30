-- Prove2me | Theorems.hex_76.hex_1d.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_mv_opens
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.mv_opens
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:39.800653+00:00
-- url     : https://prove2.me/theorems/761dd1cc-744a-5d82-9429-dda2e0789a20
-- title:
--   Step Pf: mv opens
-- statement:
--   The Step Pf construction uses the mv opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L230-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L230-L243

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.mv_opens {X : Scheme.{0}} (A B : X.Opens) :
    LateralTheory.KummerTheory.ContCut.IsMV (X.homOfLE (inf_le_left : A ⊓ B ≤ A)) (X.homOfLE inf_le_right)
      (X.homOfLE (le_sup_left : A ≤ A ⊔ B)) (X.homOfLE le_sup_right) := by sorry
