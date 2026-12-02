-- Prove2me | Theorems.hex_64.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_MemBall_posDef_transpose_block
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Univ.MemBall.posDef_transpose_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T17:30:55.401382+00:00
-- url     : https://prove2.me/theorems/64dd533d-f055-5505-b768-fadaac58eaf7
-- title:
--   Mem Ball: pos Def transpose block
-- statement:
--   The Mem Ball construction uses the pos Def transpose block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallDomainIffPosDef.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallDomainIffPosDef.lean#L137-L143

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_8d.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallDomainIffPosDef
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
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.MemBall

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Univ.MemBall.posDef_transpose_block {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (Z : Matrix m n ℂ) :
    (1 - Zᵀᴴ * Zᵀ).PosDef ↔ (1 - Zᴴ * Z).PosDef := by sorry
