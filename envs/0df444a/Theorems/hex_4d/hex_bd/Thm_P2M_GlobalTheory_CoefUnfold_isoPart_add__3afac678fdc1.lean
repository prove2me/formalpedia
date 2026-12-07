-- Prove2me | Theorems.hex_4d.hex_bd.Thm_P2M_GlobalTheory_CoefUnfold_isoPart_add__3afac678fdc1
-- name    : P2M_GlobalTheory_CoefUnfold_isoPart_add__3afac678fdc1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:18:45.90717+00:00
-- url     : https://prove2.me/theorems/4dbd6b33-5bee-5500-8758-97261fa29949
-- title:
--   P2 M Global Theory Coef Unfold iso Part add  3afac678fdc1: P2 M Global Theory Coef Unfold iso Part add  3afac678fdc1
-- statement:
--   The P2 M Global Theory Coef Unfold iso Part add  3afac678fdc1 construction uses the P2 M Global Theory Coef Unfold iso Part add  3afac678fdc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedThetaCoefficientEqIsotropicIntegral.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RestrictedThetaCoefficientEqIsotropicIntegral.lean#L28-L31

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_6b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsotropicDualFrameOfSplitEmbeddingStatement
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_e6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicDualMiddlePartsSymplecticOrthogonalStatement
import Definitions.hex_44.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomSpaceDualIsotropicMiddleDecompositionStatement
import Definitions.hex_8e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralHomFundamentalDomainIsotropicSplitCoordsStatement
import Definitions.hex_dd.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicPartRationalCharactersAdelicMatricesStatement
import Definitions.hex_14.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierInversionZeroCompactQuotientStatement
import Definitions.hex_9a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProductMeanContinuousPeriodicDualVariableStatement
import Definitions.hex_0c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoeffIsotropicTranslatesEqFourierCoeffsStatement
import Definitions.hex_68.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicMeanThetaProductConjEqRestrictionProducStatement
import Definitions.hex_5b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqSetIntegralTsumRationalTranslatesStatement
import Definitions.hex_e1.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableMatrixCoeffAdelicIsotropicPartStatement
import Definitions.hex_05.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedThetaCoefficientEqIsotropicIntegral
import Theorems.hex_dc.hex_79.Thm_P2M_GlobalTheory_TowerResNonzero_isoPart_add__424aa0493cb6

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefUnfold

theorem P2M_GlobalTheory_CoefUnfold_isoPart_add__3afac678fdc1 {D : D7} (V W : HSp D) {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E) (y z : Mx D W.rank r) :
    isoPart V W C (y + z) = isoPart V W C y + isoPart V W C z := by sorry

alias «GlobalTheory».«CoefUnfold».«isoPart_add'» := P2M_GlobalTheory_CoefUnfold_isoPart_add__3afac678fdc1
