-- Prove2me | Theorems.hex_95.hex_8a.Thm_PI_AmpOrbQuot_rstab_mul
-- name    : PI.AmpOrbQuot.rstab_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:39:37.325613+00:00
-- url     : https://prove2.me/theorems/958a2a28-aaa6-59e8-9a27-b16f0dabe1f8
-- title:
--   Amp Orb Quot: rstab mul
-- statement:
--   The Amp Orb Quot construction uses the rstab mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L190-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/IsClosedRStab.lean#L190-L191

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
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}

theorem PI.AmpOrbQuot.rstab_mul (hg : g ∈ UH (Hpk k r)) {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ RStab k r g) (hb : b ∈ RStab k r g) : a * b ∈ RStab k r g := by sorry
