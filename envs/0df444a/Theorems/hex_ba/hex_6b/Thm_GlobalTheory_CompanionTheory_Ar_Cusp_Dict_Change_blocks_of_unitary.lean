-- Prove2me | Theorems.hex_ba.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Change_blocks_of_unitary
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Change.blocks_of_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T17:30:12.750076+00:00
-- url     : https://prove2.me/theorems/ba6b60ae-5bd4-5c4c-b77c-4473bafab472
-- title:
--   Change: blocks of unitary
-- statement:
--   The Change construction uses the blocks of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameChangeUnitary.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameChangeUnitary.lean#L34-L54

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_da.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameChangeUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Change

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Change.blocks_of_unitary {j j' : ℕ} (u : Matrix (Sg j j') (Sg j j') ℂ) (hu : uᴴ * sgI j j' * u = sgI j j')
    (h : uᴴ * u = 1) : u.toBlocks₂₁ = 0 ∧ u.toBlocks₁₂ = 0 := by sorry
