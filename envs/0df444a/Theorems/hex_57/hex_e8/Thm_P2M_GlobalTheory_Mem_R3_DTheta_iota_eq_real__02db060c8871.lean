-- Prove2me | Theorems.hex_57.hex_e8.Thm_P2M_GlobalTheory_Mem_R3_DTheta_iota_eq_real__02db060c8871
-- name    : P2M_GlobalTheory_Mem_R3_DTheta_iota_eq_real__02db060c8871
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:24.72524+00:00
-- url     : https://prove2.me/theorems/57e86d1b-f887-5ed0-95c8-f94a579525eb
-- title:
--   P2 M Global Theory Mem R3 DTheta iota eq real  02db060c8871: P2 M Global Theory Mem R3 DTheta iota eq real  02db060c8871
-- statement:
--   The P2 M Global Theory Mem R3 DTheta iota eq real  02db060c8871 construction uses the P2 M Global Theory Mem R3 DTheta iota eq real  02db060c8871 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L364-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodProjectorSmallestSpaceForms.lean#L364-L373

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem P2M_GlobalTheory_Mem_R3_DTheta_iota_eq_real__02db060c8871 (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m)
    (hTop : TopMultH R) (hch : R.IsChain) (hS : StepLev R F) (hT : TopLev R F) (hP : RowProj R F)
    {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (X : RowSide D EE) (b : Bool)
    (I : RowIds X (toChainReal R F tupT hm hTop) b) {n : ℕ} {bs : OrthonormalBasis (Fin n) ℂ EE}
    {ty : Fin n → D.what₂.FT} (hR : RowSideReal X (toChainReal R F tupT hm hTop) b I bs ty)
    (μ : D.what₂.Tup) (hμ : Used0 D μ) (a : X.Amb μ) (t : T) (ht : tupT μ = t) (y' : (R.HX t).H)
    (hu : (I.jX μ hμ ((X.multTop μ).symm a)).1 = R.cX.toMap R.prX ((R.HX t).e y')) :
    (I.jE (X.iota μ a)).1 = PiTensorProduct.lift (R.HE.e (R.Th t y')) := by sorry

alias «GlobalTheory».«Mem».«R3».«DTheta».«iota_eq_real'» := P2M_GlobalTheory_Mem_R3_DTheta_iota_eq_real__02db060c8871
