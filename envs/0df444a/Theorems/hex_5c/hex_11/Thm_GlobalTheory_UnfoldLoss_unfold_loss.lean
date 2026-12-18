-- Prove2me | Theorems.hex_5c.hex_11.Thm_GlobalTheory_UnfoldLoss_unfold_loss
-- name    : GlobalTheory.UnfoldLoss.unfold_loss
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:10:33.88485+00:00
-- url     : https://prove2.me/theorems/5c11d2e5-bfcb-57ba-aa06-0a576e939a61
-- title:
--   Unfold Loss: unfold loss
-- statement:
--   The Unfold Loss construction uses the unfold loss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovedTensorUnfoldingIntegralValuationLossBound.lean#L182-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MovedTensorUnfoldingIntegralValuationLossBound.lean#L182-L192

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFlatIntegrand
import Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCosetOfIsTensor
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemVarLat
import Definitions.hex_73.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqVolumeSumCharacterTwistedCosetsStatement
import Definitions.hex_00.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VariablesUniformizerPowerLatticeBasisOpenVolumeStatement
import Definitions.hex_b6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepVariablesCountGridLocalFlipGridLeStatement
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffValuationLossFinsetSumAndInvPowStatement
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPlaceValuationResidueFieldCardEqZeroOfNotMeStatement
import Definitions.hex_2a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedStaircaseTensorPeriodicUniformizerPowStatement
import Definitions.hex_69.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharNegUnfoldingPhaseMulUniformizerPowLatticeStatement
import Definitions.hex_b5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedTensorChosenPlaceCoeffValuationLossLeStatement
import Definitions.hex_20.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedTensorFactorCoeffValuationLossLeAwayPrimeStatement
import Definitions.hex_88.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffValuationLossLeAddCharNegUnfoldingPhaseStatement
import Definitions.hex_56.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedTensorUnfoldingIntegralValuationLossBound
import Theorems.hex_87.hex_11.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_term
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_0c.hex_ba.Thm_PI_KLW_NO_eps
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RowTest GlobalTheory.SumSize GlobalTheory.RowClaim
open Formalism.DivisionValues (vw lw)
open MeasureTheory ValuativeRel GlobalTheory.UnfoldLoss
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.UnfoldLoss

theorem GlobalTheory.UnfoldLoss.unfold_loss : ∃ CF0 : ℝ, ∀ CF : ℝ, CF0 ≤ CF → ∃ c₂ : ℝ, ∀ ε : ℝ, ∃ x₀ : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D), large₂.sc.eps = ε → x₀ ≤ large₂.sc.x →
    ∀ (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 T : Type) (A : FamIn D.what₂.LL Γ Pl0 T D.R.m)
      (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), HidaSetting large₂ R F →
      ∀ ch : Choice R, ch.Is → ch.AtScale CF large₂.sc.b → ch.FieldOK →
      ∀ (t : T) (Φ : ch.G.Datum), ∀ β ∈ ch.S.supp t Φ, ∀ (P : locPl ch.G t) (w : PlL D),
        ((P : Pl D.host.E) ∈ ch.G.pl.W0 ∨ ((Formalism.EigenvalueLevelCeiling.plc (P : Pl D.host.E) : ℕ) : 𝓞 D.what₂.LL) ∉ w.asIdeal) →
        ∀ c : ℝ, 0 ≤ c → (∀ z, LossLe w (Tflip ch.W ch.S.B t Φ P z) c) →
        ∀ X Y, LossLe w ((ch.S.term t Φ β P).datum X Y) (c + c₂ * (D.R.m : ℝ) ^ 2 * (bigN D : ℝ) ^ 2 * (cosExp ch.G P : ℝ) *
          (vw w ((resCard (Kw (P : Pl D.host.E)) : ℕ) : D.what₂.LL) : ℝ)) := by sorry
