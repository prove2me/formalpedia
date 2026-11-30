-- Prove2me | Theorems.hex_db.hex_2d.Thm_PI_AmpOrbQuot_isClosed_NS
-- name    : PI.AmpOrbQuot.isClosed_NS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:33:35.962238+00:00
-- url     : https://prove2.me/theorems/db2daeaa-a53b-52ee-9b77-9d7db24c0459
-- title:
--   Amp Orb Quot: is Closed NS
-- statement:
--   The Amp Orb Quot construction uses the is Closed NS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L164-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L164-L200

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Theorems.hex_72.hex_20.Thm_ReciprocityTheory_Gal_isClosed_NS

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

theorem PI.AmpOrbQuot.isClosed_NS : IsClosed (NS k r) := by sorry
