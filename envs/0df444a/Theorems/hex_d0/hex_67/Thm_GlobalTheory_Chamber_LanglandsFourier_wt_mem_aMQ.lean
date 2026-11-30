-- Prove2me | Theorems.hex_d0.hex_67.Thm_GlobalTheory_Chamber_LanglandsFourier_wt_mem_aMQ
-- name    : GlobalTheory.Chamber.LanglandsFourier.wt_mem_aMQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:03:17.781124+00:00
-- url     : https://prove2.me/theorems/d067ddf5-8b7f-5d5a-ad40-7b4895854f46
-- title:
--   Langlands Fourier: wt mem a MQ
-- statement:
--   The Langlands Fourier construction uses the wt mem a MQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EpsilonAlternatingSumZero.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EpsilonAlternatingSumZero.lean#L43-L46

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSumStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_89.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonAlternatingSumZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.LanglandsFourier
variable {k : ℕ}

theorem GlobalTheory.Chamber.LanglandsFourier.wt_mem_aMQ (P S : Finset (SV k)) (hS : S ⊆ P) {u : SV k} (hu : u ∈ P) : wt S u ∈ aMQ (aP P) S := by sorry
