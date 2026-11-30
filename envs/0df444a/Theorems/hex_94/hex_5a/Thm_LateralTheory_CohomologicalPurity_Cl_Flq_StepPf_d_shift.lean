-- Prove2me | Theorems.hex_94.hex_5a.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_StepPf_d_shift
-- name    : LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.d_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:53.808569+00:00
-- url     : https://prove2.me/theorems/945af5ab-1297-5439-8b7e-150595a397f9
-- title:
--   Step Pf: d shift
-- statement:
--   The Step Pf construction uses the d shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafStepPf.lean#L112-L117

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

theorem LateralTheory.CohomologicalPurity.Cl.Flq.StepPf.d_shift {K : Cx R} {n : ℤ} {A : Scheme.{0}} (x : Sec (K.X (n - 1)) A) :
    Sec.map (K.d (n - 1) (n - 1 + 1)) x = 0 ↔ Sec.map (K.d (n - 1) n) x = 0 := by sorry
