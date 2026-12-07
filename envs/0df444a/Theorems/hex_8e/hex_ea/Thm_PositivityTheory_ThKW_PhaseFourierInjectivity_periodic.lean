-- Prove2me | Theorems.hex_8e.hex_ea.Thm_PositivityTheory_ThKW_PhaseFourierInjectivity_periodic
-- name    : PositivityTheory.ThKW.PhaseFourierInjectivity.periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:47:12.333064+00:00
-- url     : https://prove2.me/theorems/8eeaf608-210e-5a1c-99d5-8945ab968aaf
-- title:
--   Phase Fourier Injectivity: periodic
-- statement:
--   The Phase Fourier Injectivity construction uses the periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/Periodic.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/Periodic.lean#L17-L26

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_1c.hex_75.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SetIntegralAddRight
import Definitions.hex_b5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralCompAut
import Definitions.hex_4f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatricesDiscreteCocompactAdelicMatrixSpaStatement
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Periodic
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_SW_HaarLevel_periodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.PhaseFourierInjectivity
open PositivityTheory.ThKW.ModulusFactorDefinition

theorem PositivityTheory.ThKW.PhaseFourierInjectivity.periodic {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
    {f : WOF F E nS (nT + nT) → ℂ} (hf : IsThetaFunOF σ JS (GlobalTheory.WeilSchrodinger.DblTargetF.dblG JT) ξ₀ ψ f) :
    ∀ γ ∈ ratLF F E nS nT, ∀ v : WOF F E nS nT,
      f (dC (AF F ⊗[F] E) nT * (γ + v)) = f (dC (AF F ⊗[F] E) nT * v) := by sorry
