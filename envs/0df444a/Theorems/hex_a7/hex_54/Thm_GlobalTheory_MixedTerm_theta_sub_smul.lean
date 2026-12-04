-- Prove2me | Theorems.hex_a7.hex_54.Thm_GlobalTheory_MixedTerm_theta_sub_smul
-- name    : GlobalTheory.MixedTerm.theta_sub_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:17.683023+00:00
-- url     : https://prove2.me/theorems/a75436e7-54db-529c-858d-d0fc6c729b1d
-- title:
--   Mixed Term: theta sub smul
-- statement:
--   The Mixed Term construction uses the theta sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelThetaTermsSummableHeightBound.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelThetaTermsSummableHeightBound.lean#L43-L46

import Mathlib
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_4f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EnormMixedModelTermLeISupStatement
import Definitions.hex_37.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermLinearThetaFunctionsStatement
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupNormWordSumSubLeAndDerivativeCostStatement
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralMatricesSeparatingRationalPairingStatement
import Definitions.hex_48.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumLeOfLatticeCoordsQuadraticDecayStatement
import Definitions.hex_dc.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermDerivAlongRationalPairingStatement
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermBoundedDenominatorsMovedLevelStatement
import Definitions.hex_10.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelThetaTermsSummableHeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ENNReal
open GlobalTheory GlobalTheory.MixedTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.MixedTerm.theta_sub_smul {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {G H : WO V W → ℂ} (c : ℂ)
    (hG : IsThetaFunO ψ V W G) (hH : IsThetaFunO ψ V W H) : IsThetaFunO ψ V W (G - c • H) := by sorry
