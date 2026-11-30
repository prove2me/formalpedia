-- Prove2me | Theorems.hex_bc.hex_14.Thm_PI_AmpOrbQuot_Eset_exists
-- name    : PI.AmpOrbQuot.Eset_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:44.731126+00:00
-- url     : https://prove2.me/theorems/bc14f2ee-7c94-4fe0-b6a7-a4b410c36d67
-- title:
--   Amp Orb Quot: Eset exists
-- statement:
--   The Amp Orb Quot construction uses the Eset exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfDet.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfDet.lean#L204-L206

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
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
variable {g μR K}

theorem PI.AmpOrbQuot.Eset_exists {y : PairSp k r} (h : ∃ m, Phi g μR K m y ≠ 0) : ∃ m, y ∈ Eset g μR K m := by sorry
