-- Prove2me | Theorems.hex_d8.hex_2b.Thm_GlobalTheory_CoefBase_xPt_eq
-- name    : GlobalTheory.CoefBase.xPt_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:03:54.595067+00:00
-- url     : https://prove2.me/theorems/d82b3149-1e1e-5080-aca5-7156e87d967a
-- title:
--   Coef Base: x Pt eq
-- statement:
--   The Coef Base construction uses the x Pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CastRealAll.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CastRealAll.lean#L45-L62

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_22.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPerfectPairingCoefficientSpaceTensorModelStatement
import Definitions.hex_83.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylKTypeTensorEqContragredientTranslatesSpanStatement
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightBaseParEqNegLowestKTypeStatement
import Definitions.hex_75.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CastRealAll
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a0.hex_17.Thm_Formalism_L2_Theta_rank_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowReal
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefBase
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}

theorem GlobalTheory.CoefBase.xPt_eq (ch : Choice R) (hO : ch.W.Over R) (h0 : PosOnb ch.W (.grid 0 D.R.m)) (g : Gc D.what₂.Tau (rowSizes D)) :
    xPt ch g = realAll R.θ D.sp.X' (fun τ => GlobalTheory.DefLift.unfr R.MX τ
      ((castU (rank_X ch) (g.2 0 τ) : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ)) := by sorry
