-- Prove2me | Theorems.hex_d5.hex_e7.Thm_PI_AmpOrbQuot_isClosed_Nset
-- name    : PI.AmpOrbQuot.isClosed_Nset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:17.090909+00:00
-- url     : https://prove2.me/theorems/d5e70ffe-d7f1-5e08-92b5-b535ce04e2dd
-- title:
--   Amp Orb Quot: is Closed Nset
-- statement:
--   The Amp Orb Quot construction uses the is Closed Nset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L201-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L201-L216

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

theorem PI.AmpOrbQuot.isClosed_Nset : IsClosed (Nset k r) := by sorry
