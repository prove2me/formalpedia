-- Prove2me | Theorems.hex_c5.hex_40.Thm_GlobalTheory_GaugeVolFixer_continuous_iM
-- name    : GlobalTheory.GaugeVolFixer.continuous_iM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:57:32.929883+00:00
-- url     : https://prove2.me/theorems/c5404df7-93c8-5df4-b1bb-ab5240affc12
-- title:
--   Gauge Vol Fixer: continuous i M
-- statement:
--   The Gauge Vol Fixer construction uses the continuous i M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L578-L581
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L578-L581

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_VolumeLieE
import Definitions.hex_b4.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_HaarUniq
import Definitions.hex_ab.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityUnitaryGroupProbability
import Definitions.hex_96.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGroupGaugeVolumeInHermitianUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.GaugeVolFixer
open PI.RhsWLim PI.RhsWLim.W
variable {k r : ℕ}

theorem GlobalTheory.GaugeVolFixer.continuous_iM : Continuous (iM k r) := by sorry
