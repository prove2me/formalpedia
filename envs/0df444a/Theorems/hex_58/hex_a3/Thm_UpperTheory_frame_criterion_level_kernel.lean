-- Prove2me | Theorems.hex_58.hex_a3.Thm_UpperTheory_frame_criterion_level_kernel
-- name    : UpperTheory.frame_criterion_level_kernel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:28:01.857293+00:00
-- url     : https://prove2.me/theorems/58a3c16f-88b7-5406-a94c-243cbdd9b8b0
-- title:
--   Upper Theory: frame criterion level kernel
-- statement:
--   The Upper Theory construction uses the frame criterion level kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FrameCriterionLevelKernel.lean#L79-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FrameCriterionLevelKernel.lean#L79-L164

import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_f7.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoAdicCont
import Definitions.hex_c5.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionLevelKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg UpperTheory.V.Pr UpperTheory.V

theorem UpperTheory.frame_criterion_level_kernel :
    UpperTheory.V.Pr.CrKap := by sorry
