-- Prove2me | Theorems.hex_56.hex_bc.Thm_GlobalTheory_TriStep_Lin_per_add_left
-- name    : GlobalTheory.TriStep.Lin.per_add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:01:12.417328+00:00
-- url     : https://prove2.me/theorems/56bcf4ab-d056-5488-844c-e1f5e06532f0
-- title:
--   Lin: per add left
-- statement:
--   The Lin construction uses the per add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaLiftValueBilinear.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaLiftValueBilinear.lean#L76-L87

import Mathlib
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemTranslate
import Definitions.hex_6c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDoubleLiftAdditive
import Definitions.hex_60.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValue
import Definitions.hex_df.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodRightTranslateSobolevSepContinuous
import Definitions.hex_4e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupQuotientFundamentalDomainCocompact
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_14.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawDoubleStepLinearRelationsPeriods
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawCommonRealDatumBiThetaVacuumContraction
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedDataEqKernelDataAtLevel
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_22.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaTwoVarCombinationStatement
import Definitions.hex_da.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaLiftValueBilinear
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TriStep GlobalTheory.TriStep.Lin
open GlobalTheory.Core.Mi.SepPer
variable {D : D7}

theorem GlobalTheory.TriStep.Lin.per_add_left {ρ : ℕ} (B : BesLev D ρ) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    {φ₁ φ₂ : GA D B.A → ℂ} (h₁ : IsContAut B.A φ₁) (h₂ : IsContAut B.A φ₂) {f : GA D B.V → ℂ} (hf : f ∈ contLeft B.V) :
    B.per ψ (φ₁ + φ₂) f = B.per ψ φ₁ f + B.per ψ φ₂ f := by sorry
