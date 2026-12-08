-- Prove2me | Theorems.hex_aa.hex_01.Thm_GlobalTheory_KapRec_Eigen_iiStar_apply_eq
-- name    : GlobalTheory.KapRec.Eigen.iiStar_apply_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:51:22.982892+00:00
-- url     : https://prove2.me/theorems/aa0166e9-aae0-5dcc-9f9a-309e4b2c64d4
-- title:
--   Eigen: ii Star apply eq
-- statement:
--   The Eigen construction uses the ii Star apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IotaProjectionAdjointBasisRowEigenvalue.lean#L79-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IotaProjectionAdjointBasisRowEigenvalue.lean#L79-L113

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Definitions.hex_58.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompositeIntertwinerEqThetaLiftGoodProjectorStatement
import Definitions.hex_6f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConclOfDownIntertwines
import Definitions.hex_c8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelRowsReadingEmbeddingGoodRowsModelWithNorm
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerRowFormsEqLevelClassSumStatement
import Definitions.hex_87.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdjointCompositeLiftRowMemSpanGoodRationalFormsStatement
import Definitions.hex_5f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BasisRowMemDefiniteFamilyTypePartStatement
import Definitions.hex_fc.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IotaProjectionAdjointBasisRowEigenvalue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.KapRec GlobalTheory.KapRec.Eigen

theorem GlobalTheory.KapRec.Eigen.iiStar_apply_eq {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (S : RowSide D EE) (μ : D.what₂.Tup) (y : EE) :
    (S.iotaQ μ ∘ₗ LinearMap.adjoint (S.iotaQ μ)) y = S.iota μ (S.eOp μ (LinearMap.adjoint (S.iota μ) y)) := by sorry
