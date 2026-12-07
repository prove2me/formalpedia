-- Prove2me | Theorems.hex_86.hex_86.Thm_GlobalTheory_FockProdCoef_pure_rename
-- name    : GlobalTheory.FockProdCoef.pure_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:33:04.310561+00:00
-- url     : https://prove2.me/theorems/868662fe-1467-5654-bed5-0a13923bfd12
-- title:
--   Fock Prod Coef: pure rename
-- statement:
--   The Fock Prod Coef construction uses the pure rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerFockProductEqProdRealPlaces.lean#L114-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaInnerFockProductEqProdRealPlaces.lean#L114-L125

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_af.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOperatorsDistinctRealPlacesCommuteThetaStatement
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockCoefficientRealPlaceTwoVacuaStatement
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaInnerFockProductEqProdRealPlaces
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c9.hex_6f.Thm_GlobalTheory_ArchRec_LieAtPlace_pure_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.PairLift GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockProdCoef
variable {D : D7}
variable {ι X : Type} {A : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}
  (hadd : ∀ f f', P f → P f' → P (f + f')) (hsm : ∀ (a : ℂ) f, P f → P (a • f))
  (hA : ∀ i f, P f → P (A i f)) (hc : ∀ i j f, P f → A i (A j f) = A j (A i f))
  (Aadd : ∀ i f f', P f → P f' → A i (f + f') = A i f + A i f')
  (Asm : ∀ i (a : ℂ) f, P f → A i (a • f) = a • A i f)
include hadd hsm hA hc Aadd Asm
omit hadd hsm Aadd Asm

theorem GlobalTheory.FockProdCoef.pure_rename {κ : Type} {f : X → ℂ} (hf : P f) (e : κ → ι) (Q : MvPolynomial κ ℂ) :
    pureTensorL A f (MvPolynomial.rename e Q) = pureTensorL (fun i => A (e i)) f Q := by sorry
