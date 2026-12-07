-- Prove2me | Theorems.hex_db.hex_57.Thm_GlobalTheory_Mem_ThRead_L0_eW_injective
-- name    : GlobalTheory.Mem.ThRead.L0.eW_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:18:35.840552+00:00
-- url     : https://prove2.me/theorems/db5799bd-f4e1-56a8-83bb-6a87fde959aa
-- title:
--   L0: e W injective
-- statement:
--   The L0 construction uses the e W injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerThetaRatEqLam.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerThetaRatEqLam.lean#L31-L33

import Mathlib
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCuspFormSpaceThetaMapEqData
import Definitions.hex_ee.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapSurjectiveOntoCuspFormsUsedTuple
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapInnerEqLambdaMulRationalVectors
import Definitions.hex_5c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapOrthogonalKernelEqRationalSpan
import Definitions.hex_18.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapLabelPartPreimageRationalSpan
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_d7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLiftLabelEqFinrankFace3
import Definitions.hex_0a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerThetaRatEqLam
import Theorems.hex_59.hex_cf.Thm_GlobalTheory_Mem_RowsTieSum_eW_injective
import Theorems.hex_f3.hex_7a.Thm_GlobalTheory_Mem_RowsTie_eW_injective
import Theorems.hex_98.hex_79.Thm_GlobalTheory_Mem_ThRead_eW_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open Classical
open GlobalTheory.Mem.R3.HasLabelling
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ThRead GlobalTheory.Mem.ThRead.L0

theorem GlobalTheory.Mem.ThRead.L0.eW_injective : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (Z : GlobalTheory.Mem.R3.Rw.RationalReadingWithoutCongruence R F X0 Y), Pins R F cG → Holds R F →  ∀ i : Fin D.R.m, Function.Injective (Y.mj.eW i) := by sorry
