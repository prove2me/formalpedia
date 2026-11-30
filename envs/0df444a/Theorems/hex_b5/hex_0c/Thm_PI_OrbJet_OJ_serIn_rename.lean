-- Prove2me | Theorems.hex_b5.hex_0c.Thm_PI_OrbJet_OJ_serIn_rename
-- name    : PI.OrbJet.OJ.serIn_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:39.910155+00:00
-- url     : https://prove2.me/theorems/b50c8504-ee0a-5f31-974e-2c60c5b93a5e
-- title:
--   OJ: ser In rename
-- statement:
--   The OJ construction uses the ser In rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L104-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L104-L116

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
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

theorem PI.OrbJet.OJ.serIn_rename {Lt Lt' γ K : Type*} [CommSemiring K] (φ : Lt ↪ Lt') (T : MvPowerSeries (Lt × γ) K) :
    SerIn {v : Lt' × γ | v.1 ∈ Set.range φ}
      (MvPowerSeries.rename (φ.prodMap (Function.Embedding.refl γ)) T) := by sorry
