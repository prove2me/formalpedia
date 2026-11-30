-- Prove2me | Theorems.hex_d4.hex_0e.Thm_GlobalTheory_GaugeVolFixer_isoL_coe
-- name    : GlobalTheory.GaugeVolFixer.isoL_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:46.276458+00:00
-- url     : https://prove2.me/theorems/d40e478d-917d-53cd-a546-28bc8076f9e4
-- title:
--   Gauge Vol Fixer: iso L coe
-- statement:
--   The Gauge Vol Fixer construction uses the iso L coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L563-L565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryGroupGaugeVolumeInHermitianUnitary.lean#L563-L565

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

theorem GlobalTheory.GaugeVolFixer.isoL_coe (x : lieE (U1 k)) :
    ((isoL k r x : lieE (SW k r)) : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) =
      Lc k r (x : EuclideanSpace ℝ (Fin k × Fin k × Bool)) := by sorry
