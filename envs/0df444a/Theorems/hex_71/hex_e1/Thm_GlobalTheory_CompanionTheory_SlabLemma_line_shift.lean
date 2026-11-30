-- Prove2me | Theorems.hex_71.hex_e1.Thm_GlobalTheory_CompanionTheory_SlabLemma_line_shift
-- name    : GlobalTheory.CompanionTheory.SlabLemma.line_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:59:56.17139+00:00
-- url     : https://prove2.me/theorems/71e18480-eaf8-561e-ac0c-2f344d663ab8
-- title:
--   Slab Lemma: line shift
-- statement:
--   The Slab Lemma construction uses the line shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L49-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L49-L61

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SlabStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabLemma
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem GlobalTheory.CompanionTheory.SlabLemma.line_shift {F : G → ℝ≥0∞} {a : ℝ → G} {c : ℝ} (hadd : ∀ s t, a (s + t) = a s * a t) (u m : G) (s : ℝ)
    (hF : Measurable F) (ha : Measurable a) :
    line F a c (u, m * a s) = wt c (-s) * line F a c (u, m) := by sorry
