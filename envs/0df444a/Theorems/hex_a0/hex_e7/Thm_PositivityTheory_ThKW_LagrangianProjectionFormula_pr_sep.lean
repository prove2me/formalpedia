-- Prove2me | Theorems.hex_a0.hex_e7.Thm_PositivityTheory_ThKW_LagrangianProjectionFormula_pr_sep
-- name    : PositivityTheory.ThKW.LagrangianProjectionFormula.pr_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:54:22.736946+00:00
-- url     : https://prove2.me/theorems/a0e7488c-8110-5413-aa48-90388e3e47ae
-- title:
--   Lagrangian Projection Formula: pr sep
-- statement:
--   The Lagrangian Projection Formula construction uses the pr sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/PrSingle.lean#L66-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/PrSingle.lean#L66-L88

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_77.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedProjectionExists
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_db.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanishStatement
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_8b.hex_b2.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DCdE
import Definitions.hex_aa.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralMul
import Definitions.hex_89.hex_be.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_PrSingle
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LagrangianProjectionFormula
open PositivityTheory.ThKW.ModulusFactorDefinition PositivityTheory.ThKW.ModulusDerivativeNormalisation PositivityTheory.ThKW.PhaseFourierInjectivity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKW.LagrangianProjectionFormula.pr_sep (σ : E →ₐ[F] E) (hcc : ∀ z : AF F ⊗[F] E, cAF σ (cAF σ z) = z) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (hS : JS.det ≠ 0) (ξ₀ : E) (hξ₀ : ξ₀ ≠ 0)
    (u : Fin (nT * nS) → AF F ⊗[F] E) (h : ∀ y : WOF F E nS nT, ψ (pr σ JS ξ₀ y u) = 1) : u = 0 := by sorry
