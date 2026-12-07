-- Prove2me | Theorems.hex_64.hex_27.Thm_GlobalTheory_ConjRowCont_vecF_apply
-- name    : GlobalTheory.ConjRowCont.vecF_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:51:32.34013+00:00
-- url     : https://prove2.me/theorems/64270ade-b44e-55a6-a693-bb5b2663f19b
-- title:
--   Conj Row Cont: vec F apply
-- statement:
--   The Conj Row Cont construction uses the vec F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateIntertwinerValuesSobolevContinuous.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateIntertwinerValuesSobolevContinuous.lean#L34-L36

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_8d.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoRep
import Definitions.hex_3d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiCongrLeftUpdate
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIdentificationRespectsRealFinite
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContinuousLeftInvariantRepConjugateTensor
import Definitions.hex_76.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureSecond
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureThird
import Definitions.hex_45.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralInvOfSupport
import Definitions.hex_7e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantMultilinearMapsSmoothVectorsIntertwin
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedHolomorphicFormEqMultiplicitySpaceValue
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateIntertwinerValuesSobolevContinuous
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open scoped ContDiff
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.L2.Pj Formalism.IndefR.Datum GlobalTheory.HolDict
open scoped TensorProduct
open GlobalTheory GlobalTheory.ConjRowCont
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) {S : D.what₂.Tau → SPar} (M : DSModel (D.sp.Y 0) S)

theorem GlobalTheory.ConjRowCont.vecF_apply (c : ∀ τ, M.H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)) (y : ∀ τ, M.H τ) (τ : D.what₂.Tau) :
    vecF X M c y (X.pl.symm τ) = c τ (y τ) := by sorry
