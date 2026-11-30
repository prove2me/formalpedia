-- Prove2me | Theorems.hex_91.hex_a5.Thm_PI_OrbJet_OJ_pEmb_apply
-- name    : PI.OrbJet.OJ.pEmb_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:43.757654+00:00
-- url     : https://prove2.me/theorems/91a5576b-d67b-5bbe-8458-12c60859453a
-- title:
--   OJ: p Emb apply
-- statement:
--   The OJ construction uses the p Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L16-L16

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
variable {Lt Lt' : Type} {N0 N1 : ℕ}

theorem PI.OrbJet.OJ.pEmb_apply (φ : Lt ↪ Lt') (γ : Type) (v : Lt × γ) : pEmb φ γ v = (φ v.1, v.2) := by sorry
