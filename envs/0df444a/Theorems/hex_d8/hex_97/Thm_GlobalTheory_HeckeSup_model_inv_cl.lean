-- Prove2me | Theorems.hex_d8.hex_97.Thm_GlobalTheory_HeckeSup_model_inv_cl
-- name    : GlobalTheory.HeckeSup.model_inv_cl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:50:14.843098+00:00
-- url     : https://prove2.me/theorems/d897115a-a698-58ba-a4c6-a91a1d7ddce7
-- title:
--   Hecke Sup: model inv cl
-- statement:
--   The Hecke Sup construction uses the model inv cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseEmbeddingReadingEvalAdelicFunction.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseEmbeddingReadingEvalAdelicFunction.lean#L38-L42

import Mathlib
import Definitions.hex_90.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransformIntegral
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftSubTranslate
import Definitions.hex_b7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenReadsOfUnitAt
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionThirdStatement
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_00.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseEmbeddingReadingEvalAdelicFunction
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSup
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev Formalism.L2.NTheta
open GlobalTheory.IndefiniteRowSideFullHecke.LatticesOverBalls
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.HeckeSup.model_inv_cl (hHW : R.models_HW) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (z : (R.HW i σ).H) (v : (R.MW i σ).Vec) :
    ∀ k ∈ levG (Wc D i) (R.βW i) (R.datWp i R.triv), ∀ h, (R.HW i σ).e z v (h * k) = (R.HW i σ).e z v h := by sorry
