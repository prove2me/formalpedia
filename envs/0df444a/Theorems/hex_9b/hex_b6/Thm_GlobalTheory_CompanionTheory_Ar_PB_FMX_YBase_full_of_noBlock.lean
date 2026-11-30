-- Prove2me | Theorems.hex_9b.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_YBase_full_of_noBlock
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.YBase.full_of_noBlock
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:11:15.212821+00:00
-- url     : https://prove2.me/theorems/9bb68d21-fc00-4cba-9713-e30f2363dceb
-- title:
--   YBase: full of no Block
-- statement:
--   The YBase construction uses the full of no Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BasePartYvEqAlgebraMapXb.lean#L36-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BasePartYvEqAlgebraMapXb.lean#L36-L61

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_57.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartYvEqAlgebraMapXb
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.YBase
variable {Ψ : Type} {p q : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.YBase.full_of_noBlock (K₀ : Type) (t : StepIx Ψ p q)
    (h : ∀ r, blkF Ψ p q K₀ r ≠ some (.inr t)) : (t.2 : ℕ) + 1 = rk Ψ p q t.1 := by sorry
