-- Prove2me | Theorems.hex_92.hex_45.Thm_P2M_PI_AmpOrbQuot_n__X_6153d4acaa95
-- name    : P2M_PI_AmpOrbQuot_n__X_6153d4acaa95
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:23.093921+00:00
-- url     : https://prove2.me/theorems/9245127f-6f7a-517c-a681-c8abf7bacd72
-- title:
--   P2 M PI Amp Orb Quot n  X 6153d4acaa95: P2 M PI Amp Orb Quot n  X 6153d4acaa95
-- statement:
--   The P2 M PI Amp Orb Quot n  X 6153d4acaa95 construction uses the P2 M PI Amp Orb Quot n  X 6153d4acaa95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L16-L18

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem P2M_PI_AmpOrbQuot_n__X_6153d4acaa95 {i : Fin (2 * r + k + 1)} (h : i.val < r) : nβ k r i = i.val := by sorry

alias «PI».«AmpOrbQuot».«nβ_X» := P2M_PI_AmpOrbQuot_n__X_6153d4acaa95
