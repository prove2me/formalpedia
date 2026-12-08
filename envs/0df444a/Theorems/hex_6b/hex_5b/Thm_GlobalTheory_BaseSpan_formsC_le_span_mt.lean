-- Prove2me | Theorems.hex_6b.hex_5b.Thm_GlobalTheory_BaseSpan_formsC_le_span_mt
-- name    : GlobalTheory.BaseSpan.formsC_le_span_mt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:54.113358+00:00
-- url     : https://prove2.me/theorems/6b5b6e5b-91d4-55e9-aa4e-80ac6b195f4c
-- title:
--   Base Span: forms C le span mt
-- statement:
--   The Base Span construction uses the forms C le span mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexFormsBaseLevelLeSpanIntegral.lean#L71-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexFormsBaseLevelLeSpanIntegral.lean#L71-L104

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicLatticeFgAndSpansValueSpace
import Definitions.hex_cf.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdelicPointLatticeIsLattice
import Definitions.hex_6d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportTermSubset
import Definitions.hex_0d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseLevelCharacterMemCoefficientRingStatement
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_b5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFormsBaseLevelLeSpanIntegral
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000open Formalism.L2.Host (embLL0)
noncomputable section
open GlobalTheory GlobalTheory.BaseSpan

theorem GlobalTheory.BaseSpan.formsC_le_span_mt : ∀ (D : D7) (X : RealSide D) (E : IntegralHeckeForms.XD D) (Y : SerSide X E) (i : D.ntw.Tw) (j : Fin D.R.m) (b : Bool),
    ∀ F ∈ (Y.Z.ρ.B i j b).formsC (Y.Z.ρ.tw i b 0 ∅ 1),
      F ∈ Submodule.span ℂ (Y.Z.ρ.mt i j b 0 ∅ 1 : Set (Bridge.Gf (Vc D j) → PolF D (Wc D j).rank (Vc D j).rank)) := by sorry
