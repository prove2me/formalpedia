-- Prove2me | Theorems.hex_c7.hex_fe.Thm_GlobalTheory_CompanionTheory_RgKMaj_sum_enorm_sq
-- name    : GlobalTheory.CompanionTheory.RgKMaj.sum_enorm_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:52.749373+00:00
-- url     : https://prove2.me/theorems/c7fe35fb-431e-512a-b747-df468b894014
-- title:
--   Rg KMaj: sum enorm sq
-- statement:
--   The Rg KMaj construction uses the sum enorm sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/MaximalCompactStatement.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/MaximalCompactStatement.lean#L38-L42

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_b5.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MaximalCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKMaj

theorem GlobalTheory.CompanionTheory.RgKMaj.sum_enorm_sq {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ∑ i, ‖z i‖ₑ ^ 2 = ENNReal.ofReal (∑ i, ‖z i‖ ^ 2) := by sorry
