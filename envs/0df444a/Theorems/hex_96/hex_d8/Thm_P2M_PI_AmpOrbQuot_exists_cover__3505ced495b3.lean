-- Prove2me | Theorems.hex_96.hex_d8.Thm_P2M_PI_AmpOrbQuot_exists_cover__3505ced495b3
-- name    : P2M_PI_AmpOrbQuot_exists_cover__3505ced495b3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:05.204242+00:00
-- url     : https://prove2.me/theorems/96d87d61-0d49-55f1-a226-e0c4734286f3
-- title:
--   P2 M PI Amp Orb Quot exists cover  3505ced495b3: P2 M PI Amp Orb Quot exists cover  3505ced495b3
-- statement:
--   The P2 M PI Amp Orb Quot exists cover  3505ced495b3 construction uses the P2 M PI Amp Orb Quot exists cover  3505ced495b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfDet.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfDet.lean#L23-L26

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem P2M_PI_AmpOrbQuot_exists_cover__3505ced495b3 : ∃ K : ℕ → Set (Mt k r), (∀ n, IsCompact (K n)) ∧ ∀ x, ∃ n, x ∈ interior (K n) := by sorry

alias «PI».«AmpOrbQuot».«exists_cover'» := P2M_PI_AmpOrbQuot_exists_cover__3505ced495b3
