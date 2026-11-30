-- Prove2me | Theorems.hex_9e.hex_aa.Thm_PI_AmpOrbQuot_pairMeas_null
-- name    : PI.AmpOrbQuot.pairMeas_null
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:33:36.528217+00:00
-- url     : https://prove2.me/theorems/9eaad578-90cd-5405-a48a-d170777b2fe5
-- title:
--   Amp Orb Quot: pair Meas null
-- statement:
--   The Amp Orb Quot construction uses the pair Meas null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L202-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L202-L208

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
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

theorem PI.AmpOrbQuot.pairMeas_null (L : LocBessel k r) [SFinite L.μN] (hc : L.μN (NS k r)ᶜ = 0) :
    pairMeas L {y | y.1.2 ∉ NS k r} = 0 := by sorry
