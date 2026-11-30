-- Prove2me | Theorems.hex_95.hex_47.Thm_GlobalTheory_Published_discreteSeriesExists_iff_upq
-- name    : GlobalTheory.Published.discreteSeriesExists_iff_upq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:54:22.455091+00:00
-- url     : https://prove2.me/theorems/9547db08-25ff-50d5-8bfc-f65bc9f9eb62
-- title:
--   Published: discrete Series Exists iff upq
-- statement:
--   The Published construction uses the discrete Series Exists iff upq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDiscreteSeriesExists.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDiscreteSeriesExists.lean#L15-L15

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Published.discreteSeriesExists_iff_upq : DiscreteSeriesExists ↔ DiscreteSeriesUpqExists := by sorry
