-- Prove2me | Theorems.hex_7c.hex_22.Thm_GlobalTheory_admissible_shape_and_epsilon_at_every_localisation_main
-- name    : GlobalTheory.admissible_shape_and_epsilon_at_every_localisation.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:07:37.92404+00:00
-- url     : https://prove2.me/theorems/7c22de41-9f3e-5537-8fc9-d9fd47a7818c
-- title:
--   admissible shape and epsilon at every localisation: main
-- statement:
--   The admissible shape and epsilon at every localisation construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleShapeAndEpsilonAtEveryLocalisation.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleShapeAndEpsilonAtEveryLocalisation.lean#L9-L12

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_2c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedLift
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleShapeAndEpsilonAtEveryLocalisation
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_99.hex_c6.Thm_GlobalTheory_TameFixedLift_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.admissible_shape_and_epsilon_at_every_localisation

theorem GlobalTheory.admissible_shape_and_epsilon_at_every_localisation.main : ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.CyclotomicCompletionAdmissible (D := D) i ∧ TruncatedSeriesCountingIdentities.CyclotomicInertiaImage (D := D) i := by sorry
