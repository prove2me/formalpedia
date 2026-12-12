-- Prove2me | Theorems.hex_79.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Fan_DomZ_continuous_quadOf
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.DomZ.continuous_quadOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:25:05.038545+00:00
-- url     : https://prove2.me/theorems/79fd62a3-370e-5467-a727-fc1a58933a1c
-- title:
--   Dom Z: continuous quad Of
-- statement:
--   The Dom Z construction uses the continuous quad Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/IntegerLatticeDominates.lean#L22-L24

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_32.hex_16.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_RatFormPosOfIntPos
import Definitions.hex_b4.hex_5e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IntegerLatticeDominates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.DomZ
open Matrix

theorem GlobalTheory.CompanionTheory.Ar.Fan.DomZ.continuous_quadOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadOf A) := by sorry
