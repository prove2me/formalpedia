-- Prove2me | Theorems.hex_b3.hex_7c.Thm_GlobalTheory_CompanionTheory_GradFlag_pM_conjTranspose
-- name    : GlobalTheory.CompanionTheory.GradFlag.pM_conjTranspose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:59:27.267645+00:00
-- url     : https://prove2.me/theorems/b37c8203-2cb0-5d7c-b8b6-17e590fd833d
-- title:
--   Grad Flag: p M conj Transpose
-- statement:
--   The Grad Flag construction uses the p M conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FlagFacts.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FlagFacts.lean#L51-L53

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

theorem GlobalTheory.CompanionTheory.GradFlag.pM_conjTranspose (h : Aᴴ = A) : (pM A)ᴴ = pM A := by sorry
