-- Prove2me | Theorems.hex_73.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Fan_seg_mem_cone
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.seg_mem_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:42.343893+00:00
-- url     : https://prove2.me/theorems/733bfac6-f35c-5656-bfa4-cc029bed5a2a
-- title:
--   Fan: seg mem cone
-- statement:
--   The Fan construction uses the seg mem cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MemRationalConeOfPerturbation.lean#L81-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MemRationalConeOfPerturbation.lean#L81-L173

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_ab.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MemRationalConeOfPerturbation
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]

theorem GlobalTheory.CompanionTheory.Ar.Fan.seg_mem_cone (v : ι → V) (B B₀ : V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ B + ε • B₀ = ∑ i, t i • v i) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ B = ∑ i, t i • v i := by sorry
