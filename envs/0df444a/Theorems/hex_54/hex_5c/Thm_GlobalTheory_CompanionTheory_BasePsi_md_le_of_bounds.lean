-- Prove2me | Theorems.hex_54.hex_5c.Thm_GlobalTheory_CompanionTheory_BasePsi_md_le_of_bounds
-- name    : GlobalTheory.CompanionTheory.BasePsi.md_le_of_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:30.402473+00:00
-- url     : https://prove2.me/theorems/545c40f6-230d-5c4f-a9b6-5cdc36fee839
-- title:
--   Base Psi: md le of bounds
-- statement:
--   The Base Psi construction uses the md le of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesVanishesLargeModule.lean#L24-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesVanishesLargeModule.lean#L24-L54

import Mathlib
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormula
import Definitions.hex_75.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesVanishesLargeModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi

theorem GlobalTheory.CompanionTheory.BasePsi.md_le_of_bounds {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (B : ℝ) (c : HeightOneSpectrum (𝓞 F) → ℝ) (hc : ∀ v ∈ S, 1 ≤ c v) (b : (AF F)ˣ)
    (hinf : ∏ w : InfinitePlace F, ‖(b : AF F).1 w‖ ^ w.mult ≤ B)
    (hS : ∀ v ∈ S, ‖(b : AF F).2 v‖ ≤ c v)
    (hout : ∀ v, v ∉ S → (b : AF F).2 v ∈ v.adicCompletionIntegers F) :
    md b ≤ B * ∏ v ∈ S, c v := by sorry
