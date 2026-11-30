-- Prove2me | Theorems.hex_5f.hex_ae.Thm_GlobalTheory_CompanionTheory_GradFlag_trace_pM
-- name    : GlobalTheory.CompanionTheory.GradFlag.trace_pM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:59:28.256143+00:00
-- url     : https://prove2.me/theorems/5fae8da9-2603-59b1-bc52-6bc4c71ea8e3
-- title:
--   Grad Flag: trace p M
-- statement:
--   The Grad Flag construction uses the trace p M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FlagFacts.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FlagFacts.lean#L61-L64

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GradFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.GradFlag.trace_pM (h : A * A * A = A) : Matrix.trace (pM A) = (rk A : ℂ) := by sorry
