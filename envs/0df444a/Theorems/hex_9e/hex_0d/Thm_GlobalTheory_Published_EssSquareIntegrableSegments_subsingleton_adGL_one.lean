-- Prove2me | Theorems.hex_9e.hex_0d.Thm_GlobalTheory_Published_EssSquareIntegrableSegments_subsingleton_adGL_one
-- name    : GlobalTheory.Published.EssSquareIntegrableSegments.subsingleton_adGL_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:06:55.419057+00:00
-- url     : https://prove2.me/theorems/9e0d794d-a1fd-56df-a654-5e0a45685987
-- title:
--   Ess Square Integrable Segments: subsingleton ad GL one
-- statement:
--   The Ess Square Integrable Segments construction uses the subsingleton ad GL one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/EssSquareIntegrableSegments.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/EssSquareIntegrableSegments.lean#L23-L28

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.EssSquareIntegrableSegments
open MeasureTheory
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.Published.EssSquareIntegrableSegments.subsingleton_adGL_one : Subsingleton (AdGL k 1) := by sorry
