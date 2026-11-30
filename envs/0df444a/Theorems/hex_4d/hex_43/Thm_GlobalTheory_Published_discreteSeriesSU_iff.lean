-- Prove2me | Theorems.hex_4d.hex_43.Thm_GlobalTheory_Published_discreteSeriesSU_iff
-- name    : GlobalTheory.Published.discreteSeriesSU_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:42.827337+00:00
-- url     : https://prove2.me/theorems/4d43a0c7-afca-5159-bbb4-413368e2acfe
-- title:
--   Published: discrete Series SU iff
-- statement:
--   The Published construction uses the discrete Series SU iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesSUIff.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesSUIff.lean#L11-L11

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_e6.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
open GlobalTheory.DSSU

theorem GlobalTheory.Published.discreteSeriesSU_iff : DiscreteSeriesSU ↔ ∀ n : ℕ, 2 ≤ n → ∀ ε : Fin n → Bool, ClassS ε := by sorry
