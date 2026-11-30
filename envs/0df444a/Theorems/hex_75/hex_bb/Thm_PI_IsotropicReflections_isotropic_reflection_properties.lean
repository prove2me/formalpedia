-- Prove2me | Theorems.hex_75.hex_bb.Thm_PI_IsotropicReflections_isotropic_reflection_properties
-- name    : PI.IsotropicReflections.isotropic_reflection_properties
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:42:14.489267+00:00
-- url     : https://prove2.me/theorems/75bb677a-75db-5c89-87a2-e0a2e9698a09
-- title:
--   Isotropic Reflections: isotropic reflection properties
-- statement:
--   The Isotropic Reflections construction uses the isotropic reflection properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeylConjugationFixedColumn/ReflectionScalarDualIsotropic.lean#L237-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeylConjugationFixedColumn/ReflectionScalarDualIsotropic.lean#L237-L239

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_07.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylConjugationFixedColumn_ReflectionScalarDualIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.IsotropicReflections
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
variable {k r : ℕ}

theorem PI.IsotropicReflections.isotropic_reflection_properties : Formalism.FourierDecayAlt.Q.WeylLevelElementFacts := by sorry
