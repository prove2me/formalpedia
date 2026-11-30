-- Prove2me | Theorems.hex_99.hex_0b.Thm_PI_OrbJet_OJ_SerIn_mono
-- name    : PI.OrbJet.OJ.SerIn.mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:15:16.283078+00:00
-- url     : https://prove2.me/theorems/990b5636-a92f-4c0a-893a-2858ff343a97
-- title:
--   Ser In: mono
-- statement:
--   The Ser In construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L17-L18

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {σ K : Type*} [CommSemiring K]

theorem PI.OrbJet.OJ.SerIn.mono {S S' : Set σ} (h : S ⊆ S') {T : MvPowerSeries σ K} (hT : SerIn S T) :
    SerIn S' T := by sorry
