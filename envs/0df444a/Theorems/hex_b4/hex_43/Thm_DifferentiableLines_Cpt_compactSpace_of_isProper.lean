-- Prove2me | Theorems.hex_b4.hex_43.Thm_DifferentiableLines_Cpt_compactSpace_of_isProper
-- name    : DifferentiableLines.Cpt.compactSpace_of_isProper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:15:46.657254+00:00
-- url     : https://prove2.me/theorems/b4432b02-3684-56f2-adb5-b5d0471e3922
-- title:
--   Cpt: compact Space of is Proper
-- statement:
--   The Cpt construction uses the compact Space of is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/CompactSpaceOfIsProper.lean#L187-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/CompactSpaceOfIsProper.lean#L187-L191

import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceOfIsProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DifferentiableLines DifferentiableLines.Cpt
open AlgebraicGeometry CategoryTheory Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Points
variable {B : Type} (𝒰 : Ultrafilter B)
variable {X : Scheme.{0}} (e : B → (Sp ℂ ⟶ X))

theorem DifferentiableLines.Cpt.compactSpace_of_isProper {R : Type} [CommRing R] (p : X ⟶ Sp R) [IsProper p] (σ : R →+* ℂ) :
    CompactSpace (PtsOver p (spMap σ)) := by sorry
