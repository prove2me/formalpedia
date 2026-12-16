-- Prove2me | Theorems.hex_a4.hex_e5.Thm_GlobalTheory_T_finite_pos_def_form_sublevel
-- name    : GlobalTheory.T.finite_pos_def_form_sublevel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:48:44.764616+00:00
-- url     : https://prove2.me/theorems/a4e5f10a-da36-5f83-a0c4-739ecca7e5b9
-- title:
--   T: finite pos def form sublevel
-- statement:
--   The T construction uses the finite pos def form sublevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/FinitePosDefFormSublevelStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/FinitePosDefFormSublevelStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d8.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevel
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_4c.hex_64.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_FinitePosDefFormSublevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_pos_def_form_sublevel : ∀ (X : Type) [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X] (β : LinearMap.BilinForm ℤ X), (∀ y z, β y z = β z y) → (∀ y, y ≠ 0 → 0 < β y y) → ∀ c : ℤ, {y : X | β y y ≤ c}.Finite := by sorry
