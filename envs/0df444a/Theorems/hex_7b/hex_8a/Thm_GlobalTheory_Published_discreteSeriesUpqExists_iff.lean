-- Prove2me | Theorems.hex_7b.hex_8a.Thm_GlobalTheory_Published_discreteSeriesUpqExists_iff
-- name    : GlobalTheory.Published.discreteSeriesUpqExists_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:25.744129+00:00
-- url     : https://prove2.me/theorems/7b8a6326-f73f-5b4b-9f5e-2856f3f16241
-- title:
--   Published: discrete Series Upq Exists iff
-- statement:
--   The Published construction uses the discrete Series Upq Exists iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DiscreteSeriesUpqExistsIffDsExists.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DiscreteSeriesUpqExistsIffDsExists.lean#L24-L24

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.discreteSeriesUpqExists_iff : DiscreteSeriesUpqExists ↔ GlobalTheory.Mem.Vol.DiscreteSeriesExist := by sorry
