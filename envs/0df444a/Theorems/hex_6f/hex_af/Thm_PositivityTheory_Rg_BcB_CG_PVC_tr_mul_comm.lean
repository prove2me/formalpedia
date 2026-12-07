-- Prove2me | Theorems.hex_6f.hex_af.Thm_PositivityTheory_Rg_BcB_CG_PVC_tr_mul_comm
-- name    : PositivityTheory.Rg.BcB.CG.PVC.tr_mul_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:11.978484+00:00
-- url     : https://prove2.me/theorems/6faf21a3-bff4-5cca-927d-7ca3643518e7
-- title:
--   PVC: tr mul comm
-- statement:
--   The PVC construction uses the tr mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/TrMulComm.lean#L161-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/TrMulComm.lean#L161-L166

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PVC
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.PVC.tr_mul_comm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A B : V →L[ℂ] V) :
    LinearMap.trace ℂ V ((A * B : V →L[ℂ] V) : V →ₗ[ℂ] V) = LinearMap.trace ℂ V ((B * A : V →L[ℂ] V) : V →ₗ[ℂ] V) := by sorry
