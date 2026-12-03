-- Prove2me | Theorems.hex_69.hex_fe.Thm_orbQuotEx_of_haarLieN
-- name    : orbQuotEx_of_haarLieN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:48:47.138233+00:00
-- url     : https://prove2.me/theorems/69fe4b4d-9a2b-58e6-a4ff-9f1223347b8b
-- title:
--   orb Quot Ex of haar Lie N: orb Quot Ex of haar Lie N
-- statement:
--   The orb Quot Ex of haar Lie N construction uses the orb Quot Ex of haar Lie N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpOrbQuot.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpOrbQuot.lean#L71-L82

import Definitions.hex_05.hex_80.Def_Formalism_PeriodIntegrals_AmpOrbQ
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Definitions.hex_d0.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure
open scoped ENNReal
noncomputable section
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpOrbQuot

theorem orbQuotEx_of_haarLieN (h : PI.AmpOrbQ.HaarLieN) : PI.AmpOrbQ.OrbQuotEx := by sorry
