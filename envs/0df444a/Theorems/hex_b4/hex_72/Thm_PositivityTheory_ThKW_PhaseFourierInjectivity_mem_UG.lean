-- Prove2me | Theorems.hex_b4.hex_72.Thm_PositivityTheory_ThKW_PhaseFourierInjectivity_mem_UG
-- name    : PositivityTheory.ThKW.PhaseFourierInjectivity.mem_UG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:01:42.670421+00:00
-- url     : https://prove2.me/theorems/b47211bb-1b8d-5640-a60c-638664a7853f
-- title:
--   Phase Fourier Injectivity: mem UG
-- statement:
--   The Phase Fourier Injectivity construction uses the mem UG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/InvHerm.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/InvHerm.lean#L32-L41

import Mathlib
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilTransportAdelicSchwartzCmExtension
import Definitions.hex_36.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportWeilDatumCmExtensionStatement
import Definitions.hex_44.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedEqDiagonalLagrangianThetaIntegralStatement
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_b8.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_InvHerm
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKW.PhaseFourierInjectivity.mem_UG {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (h : GAF σ J) : matHomF σ J h ∈ UG (cA σ) (incM F Jᵀ) := by sorry
