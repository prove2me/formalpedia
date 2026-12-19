-- Prove2me | Theorems.hex_a4.hex_2c.Thm_UpperTheory_frame_criterion_kernel
-- name    : UpperTheory.frame_criterion_kernel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:36:49.972355+00:00
-- url     : https://prove2.me/theorems/a42c70ef-510a-5351-b56f-5d1e1a0e61cc
-- title:
--   Upper Theory: frame criterion kernel
-- statement:
--   The Upper Theory construction uses the frame criterion kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FrameCriterionKernel.lean#L46-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/FrameCriterionKernel.lean#L46-L146

import Definitions.hex_a3.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_CrDefs
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_1e.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FrameCriterionKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Alg UpperTheory.V.Pr UpperTheory.V

theorem UpperTheory.frame_criterion_kernel :
    UpperTheory.V.Pr.CrKer := by sorry
