-- Prove2me | Theorems.hex_9a.hex_e5.Thm_GlobalTheory_Mem_LiftOnto_L0_thetaMap_surjective
-- name    : GlobalTheory.Mem.LiftOnto.L0.thetaMap_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:21.372714+00:00
-- url     : https://prove2.me/theorems/9ae58d4c-57f9-57b4-ad6a-e638be3293f8
-- title:
--   L0: theta Map surjective
-- statement:
--   The L0 construction uses the theta Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerThetaRatEqLam.lean#L177-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerThetaRatEqLam.lean#L177-L197

import Mathlib
import Definitions.hex_90.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCuspFormSpaceThetaMapEqData
import Definitions.hex_ee.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapSurjectiveOntoCuspFormsUsedTuple
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapInnerEqLambdaMulRationalVectors
import Definitions.hex_5c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapOrthogonalKernelEqRationalSpan
import Definitions.hex_18.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapLabelPartPreimageRationalSpan
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_d7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLiftLabelEqFinrankFace3
import Definitions.hex_0a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerThetaRatEqLam
import Theorems.hex_29.hex_8f.Thm_GlobalTheory_Mem_LiftOnto_thetaMap_surjective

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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftOnto GlobalTheory.Mem.LiftOnto.L0
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.LiftOnto.L0.thetaMap_surjective : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.DiscreteSeriesExists → GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (Z : GlobalTheory.Mem.R3.Rw.RationalReadingWithoutCongruence R F X0 Y), Pins R F cG → Holds R F → HostHyp D → ∀ (i : Fin D.R.m) (t : T), Used0 D (Y.tup t) → Function.Surjective (D.what₂.thetaP (Y.tup t) ((i : ℕ) + 1)) := by sorry
