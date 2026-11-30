-- Prove2me | Theorems.hex_80.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_BlockEmbeddings_stepOf_fst
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.BlockEmbeddings.stepOf_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:04:21.666176+00:00
-- url     : https://prove2.me/theorems/80842ff3-8e8c-5d2e-8a3f-35676ac553d3
-- title:
--   Block Embeddings: step Of fst
-- statement:
--   The Block Embeddings construction uses the step Of fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/YvEqSumMinorsGMat.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/YvEqSumMinorsGMat.lean#L80-L85

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_65.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_YvEqSumMinorsGMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.BlockEmbeddings
variable {Ψ : Type} {p q : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.BlockEmbeddings.stepOf_fst (r : Ψ × Fin (p + q)) :
    (stepOf Ψ p q r).1 = .inl r.1 ∨ (stepOf Ψ p q r).1 = .inr r.1 := by sorry
