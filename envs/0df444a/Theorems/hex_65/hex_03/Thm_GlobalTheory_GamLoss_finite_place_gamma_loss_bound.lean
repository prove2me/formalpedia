-- Prove2me | Theorems.hex_65.hex_03.Thm_GlobalTheory_GamLoss_finite_place_gamma_loss_bound
-- name    : GlobalTheory.GamLoss.finite_place_gamma_loss_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:39:07.440918+00:00
-- url     : https://prove2.me/theorems/6503e821-7062-5876-ac06-95f61eda421a
-- title:
--   Gam Loss: finite place gamma loss bound
-- statement:
--   The Gam Loss construction uses the finite place gamma loss bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/GammaFactorLossAtFinitePlaces.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/GammaFactorLossAtFinitePlaces.lean#L27-L35

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGammaBound
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_73.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGammaBoundStatement
import Definitions.hex_a7.hex_aa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_GammaFactorLossAtFinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.GamLoss
open GlobalTheory.SumSize GlobalTheory.RowClaim

theorem GlobalTheory.GamLoss.finite_place_gamma_loss_bound : _root_.GlobalTheory.FunPr.ThetaLocalInputs → FinGamK := by sorry
