-- Prove2me | Theorems.hex_c1.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_finite_quot_multiplesSub
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.finite_quot_multiplesSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T17:28:48.375905+00:00
-- url     : https://prove2.me/theorems/c1e4e198-80ce-5163-b769-6276960df7cc
-- title:
--   Cusp: finite quot multiples Sub
-- statement:
--   The Cusp construction uses the finite quot multiples Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CongruenceSubgroupOfFormAutomorphisms.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CongruenceSubgroupOfFormAutomorphisms.lean#L17-L27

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

theorem GlobalTheory.CompanionTheory.Ar.Cusp.finite_quot_multiplesSub [Module.Finite ℤ L] {N : ℕ} (hN : 0 < N) :
    Finite (L ⧸ multiplesSub L N) := by sorry
