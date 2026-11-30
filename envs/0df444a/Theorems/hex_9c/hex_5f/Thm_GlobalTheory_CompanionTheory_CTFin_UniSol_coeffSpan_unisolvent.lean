-- Prove2me | Theorems.hex_9c.hex_5f.Thm_GlobalTheory_CompanionTheory_CTFin_UniSol_coeffSpan_unisolvent
-- name    : GlobalTheory.CompanionTheory.CTFin.UniSol.coeffSpan_unisolvent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:08:03.22692+00:00
-- url     : https://prove2.me/theorems/9c5fcbb3-41a5-5125-aadd-b6ac30a6dc54
-- title:
--   Uni Sol: coeff Span unisolvent
-- statement:
--   The Uni Sol construction uses the coeff Span unisolvent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimCoefficientsFiniteDetermining.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimCoefficientsFiniteDetermining.lean#L82-L86

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.UniSol

theorem GlobalTheory.CompanionTheory.CTFin.UniSol.coeffSpan_unisolvent : ∀ (K W : Type) [Group K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ K W), ∃ S : Finset K, ∀ c ∈ GlobalTheory.Published.AutFin.coeffSpan ρ, (∀ κ ∈ S, c κ = 0) → c = 0 := by sorry
