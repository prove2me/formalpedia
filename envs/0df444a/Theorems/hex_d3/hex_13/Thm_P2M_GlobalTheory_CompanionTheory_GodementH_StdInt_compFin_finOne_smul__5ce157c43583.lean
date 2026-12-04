-- Prove2me | Theorems.hex_d3.hex_13.Thm_P2M_GlobalTheory_CompanionTheory_GodementH_StdInt_compFin_finOne_smul__5ce157c43583
-- name    : P2M_GlobalTheory_CompanionTheory_GodementH_StdInt_compFin_finOne_smul__5ce157c43583
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:55:26.650076+00:00
-- url     : https://prove2.me/theorems/d313ee8c-121d-5f44-9a84-43214c2c9fc8
-- title:
--   P2 M Global Theory Companion Theory Godement H Std Int comp Fin fin One smul  5ce157c43583: P2 M Global Theory Companion Theory Godement H Std Int comp Fin fin One smul  5ce157c43583
-- statement:
--   The P2 M Global Theory Companion Theory Godement H Std Int comp Fin fin One smul  5ce157c43583 construction uses the P2 M Global Theory Companion Theory Godement H Std Int comp Fin fin One smul  5ce157c43583 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardCompactEntriesIntegral.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardCompactEntriesIntegral.lean#L17-L28

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_1f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactEntriesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementH GlobalTheory.CompanionTheory.GodementH.StdInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_GodementH_StdInt_compFin_finOne_smul__5ce157c43583 (v : HeightOneSpectrum (𝓞 F)) (z : AE F E) :
    compFin F E v (finOne F • z) = compFin F E v z := by sorry

alias «GlobalTheory».«CompanionTheory».«GodementH».«StdInt».«compFin_finOne_smul'» := P2M_GlobalTheory_CompanionTheory_GodementH_StdInt_compFin_finOne_smul__5ce157c43583
