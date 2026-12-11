-- Prove2me | Theorems.hex_a6.hex_5c.Thm_GlobalTheory_CompanionTheory_ActTr_hint_const_mul
-- name    : GlobalTheory.CompanionTheory.ActTr.hint_const_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:33:15.187722+00:00
-- url     : https://prove2.me/theorems/a65c80e3-b39e-551c-9d13-5f0a285e9e2c
-- title:
--   Act Tr: hint const mul
-- statement:
--   The Act Tr construction uses the hint const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L18-L33

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ActTr
variable {Γ Γ' : Type} [Group Γ] [Group Γ']

theorem GlobalTheory.CompanionTheory.ActTr.hint_const_mul (K : Subgroup Γ) (u : Γ → ℂ) (c : ℂ) :
    hint K (fun x => c * u x) = c * hint K u := by sorry
