-- Prove2me | Theorems.hex_7f.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_rhoM_eq_sum
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.rhoM_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:05:44.442868+00:00
-- url     : https://prove2.me/theorems/7faf39b9-858a-5bc0-afe3-1ebeda482005
-- title:
--   Fl Deg: rho M eq sum
-- statement:
--   The Fl Deg construction uses the rho M eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoCoeffGapDeltaOne.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RhoCoeffGapDeltaOne.lean#L68-L79

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_38.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoCoeffGapDeltaOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.rhoM_eq_sum (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) :
    (∑ τ : Ψ, ∑ a : Fin N, ∑ _b ∈ Finset.Ioi a, Finsupp.single (τ, a) 1 : (Ψ × Fin N) →₀ ℕ)
      = rhoM Ψ N := by sorry
