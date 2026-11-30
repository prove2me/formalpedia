-- Prove2me | Theorems.hex_58.hex_e6.Thm_PI_OrbJet_OJ_split_embDomain
-- name    : PI.OrbJet.OJ.split_embDomain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:49.517125+00:00
-- url     : https://prove2.me/theorems/58e6a2b9-c282-5ef7-ab46-035233647569
-- title:
--   OJ: split emb Domain
-- statement:
--   The OJ construction uses the split emb Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L48-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L48-L76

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

theorem PI.OrbJet.OJ.split_embDomain (φ : Lt ↪ Lt') (μ : XZ Lt N0 N1 →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.embDomain (xzEmb φ) μ) =
      (Finsupp.embDomain (pEmb φ (ℕ × Fin N0)) (Finsupp.sumFinsuppEquivProdFinsupp μ).1,
        Finsupp.embDomain (pEmb φ (Fin N0 × Fin N1)) (Finsupp.sumFinsuppEquivProdFinsupp μ).2) := by sorry
