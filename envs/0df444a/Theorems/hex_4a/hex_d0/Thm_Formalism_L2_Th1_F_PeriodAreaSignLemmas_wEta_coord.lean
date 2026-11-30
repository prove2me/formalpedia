-- Prove2me | Theorems.hex_4a.hex_d0.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_wEta_coord
-- name    : Formalism.L2.Th1.F.PeriodAreaSignLemmas.wEta_coord
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:58:55.209628+00:00
-- url     : https://prove2.me/theorems/4ad010ce-a3f6-46e9-b008-03e2efa5f3e6
-- title:
--   Period Area Sign Lemmas: w Eta coord
-- statement:
--   The Period Area Sign Lemmas construction uses the w Eta coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/QuasiPeriodConstUniqueOf.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/EisensteinTranslationProducts/AnalyticIdentityTheorems/QuasiPeriodConstUniqueOf.lean#L82-L85

import Definitions.hex_c5.hex_d8.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_ThetaZeroLogDerivative
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.PeriodAreaSignLemmas

theorem Formalism.L2.Th1.F.PeriodAreaSignLemmas.wEta_coord (L : PeriodPair) (a b : ℝ) :
    wEta L ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = (a : ℂ) * wEta L L.ω₁ + (b : ℂ) * wEta L L.ω₂ := by sorry
