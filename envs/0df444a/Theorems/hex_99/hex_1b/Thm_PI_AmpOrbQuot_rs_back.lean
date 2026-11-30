-- Prove2me | Theorems.hex_99.hex_1b.Thm_PI_AmpOrbQuot_rs_back
-- name    : PI.AmpOrbQuot.rs_back
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:19.460268+00:00
-- url     : https://prove2.me/theorems/991b3323-1866-5115-9849-64c9980e28cb
-- title:
--   Amp Orb Quot: rs back
-- statement:
--   The Amp Orb Quot construction uses the rs back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfUh.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfUh.lean#L77-L80

import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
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
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {μR : Measure (Mt k r)}

theorem PI.AmpOrbQuot.rs_back (hc : μR {x | Matrix.of x ∉ RStab k r g} = 0) :
    (μR.comap (Subtype.val : RT k r g → Mt k r)).map Subtype.val = μR := by sorry
