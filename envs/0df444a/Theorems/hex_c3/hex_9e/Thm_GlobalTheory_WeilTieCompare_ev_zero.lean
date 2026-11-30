-- Prove2me | Theorems.hex_c3.hex_9e.Thm_GlobalTheory_WeilTieCompare_ev_zero
-- name    : GlobalTheory.WeilTieCompare.ev_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:29.507162+00:00
-- url     : https://prove2.me/theorems/c39ea2b9-14a4-503f-acdb-e76a7ec8c7ce
-- title:
--   Weil Tie Compare: ev zero
-- statement:
--   The Weil Tie Compare construction uses the ev zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaContinuous.lean#L280-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ThetaContinuous.lean#L280-L281

import Mathlib
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsAddHaarMeasureIsAddFundamentalDomainPrei
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_c9.hex_a8.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B V W : HSp D} {κ : WA A B ≃+ WA V W} {σ : GA D V × GA D W → GA D A × GA D B}
  {ψ : AddChar (AF D.host.F) ℂ} {S : Type} [AddCommGroup S] [Module ℂ S]
  {ev : S →ₗ[ℂ] (WA V W → ℂ)} {E : S ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B}

theorem GlobalTheory.WeilTieCompare.ev_zero (hE : ∀ Φ, ev Φ ∘ κ = E Φ) (Φ : S) : ev Φ 0 = (E Φ : WA A B → ℂ) 0 := by sorry
