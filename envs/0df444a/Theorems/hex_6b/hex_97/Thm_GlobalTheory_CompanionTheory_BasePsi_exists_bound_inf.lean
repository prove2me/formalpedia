-- Prove2me | Theorems.hex_6b.hex_97.Thm_GlobalTheory_CompanionTheory_BasePsi_exists_bound_inf
-- name    : GlobalTheory.CompanionTheory.BasePsi.exists_bound_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:38.431486+00:00
-- url     : https://prove2.me/theorems/6b97db20-9f3a-5624-bfd7-d38f6db9e0b1
-- title:
--   Base Psi: exists bound inf
-- statement:
--   The Base Psi construction uses the exists bound inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesVanishesLargeModule.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSeriesVanishesLargeModule.lean#L12-L17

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

theorem GlobalTheory.CompanionTheory.BasePsi.exists_bound_inf {F : Type} [Field F] [NumberField F] (C : Set (Ainf F)) (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ C, ∏ w : InfinitePlace F, ‖y w‖ ^ w.mult ≤ B := by sorry
