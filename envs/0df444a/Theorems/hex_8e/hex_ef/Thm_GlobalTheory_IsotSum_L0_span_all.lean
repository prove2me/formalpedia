-- Prove2me | Theorems.hex_8e.hex_ef.Thm_GlobalTheory_IsotSum_L0_span_all
-- name    : GlobalTheory.IsotSum.L0.span_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:36:22.159043+00:00
-- url     : https://prove2.me/theorems/8eefd292-7723-530c-9161-363666927b60
-- title:
--   L0: span all
-- statement:
--   The L0 construction uses the span all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotInternalOfRead.lean#L187-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotInternalOfRead.lean#L187-L261

import Mathlib
import Definitions.hex_0d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftThetaMapInnerEqLambdaLabelPartBaseLevel
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFamilyLabelContainingFiniteTypeParts
import Definitions.hex_91.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftScalarEqLabelScalar
import Definitions.hex_c8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteTypesViaFullHeckeAlgebraEigensystems
import Definitions.hex_31.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftFormsInternalDirectSumIsotypic
import Definitions.hex_f2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DownLiftUpLiftPositiveScalarUsedTuples
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_d7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLiftLabelEqFinrankFace3
import Definitions.hex_0a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerThetaRatEqLam
import Definitions.hex_35.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotInternalOfRead
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_IsotSum_span_all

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
open GlobalTheory GlobalTheory.IsotSum GlobalTheory.IsotSum.L0
set_option maxHeartbeats 2000000

theorem GlobalTheory.IsotSum.L0.span_all : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.DiscreteSeriesExists → GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (X0 : BaseLevelRowSide D) (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (Z : GlobalTheory.Mem.R3.Rw.RationalReadingWithoutCongruence R F X0 Y), Pins R F cG → Holds R F → HostHyp D → ∀ (i : Fin D.R.m), (⨆ p, Submodule.span ℂ ((Z.jW i) '' ((s0Of R F).Wp i p : Set (Fin ((s0Of R F).dW i) → D.what₂.LL)))) = ⊤ := by sorry
