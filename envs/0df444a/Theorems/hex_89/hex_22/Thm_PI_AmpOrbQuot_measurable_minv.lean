-- Prove2me | Theorems.hex_89.hex_22.Thm_PI_AmpOrbQuot_measurable_minv
-- name    : PI.AmpOrbQuot.measurable_minv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:33:37.997832+00:00
-- url     : https://prove2.me/theorems/8922a54c-5222-5cc4-9596-2e9571782d7c
-- title:
--   Amp Orb Quot: measurable minv
-- statement:
--   The Amp Orb Quot construction uses the measurable minv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L27-L39

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem PI.AmpOrbQuot.measurable_minv : Measurable (minv (k := k) (r := r)) := by sorry
