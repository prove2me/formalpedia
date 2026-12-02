-- Prove2me | Theorems.hex_a7.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_modAct_mk
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.modAct_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T17:29:15.445155+00:00
-- url     : https://prove2.me/theorems/a7fa9e95-c10e-561b-b869-30d9a3ffb247
-- title:
--   Cusp: mod Act mk
-- statement:
--   The Cusp construction uses the mod Act mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CongruenceSubgroupOfFormAutomorphisms.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CongruenceSubgroupOfFormAutomorphisms.lean#L43-L44

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_33.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CongruenceSubgroupOfFormAutomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {R : Type} [Ring R] {L : Type} [AddCommGroup L] [Module R L]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.modAct_mk (N : ℕ) (γ : L ≃ₗ[R] L) (a : L) :
    modAct N γ (a : L ⧸ multiplesSub L N) = ((γ a : L) : L ⧸ multiplesSub L N) := by sorry
