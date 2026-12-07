-- Prove2me | Theorems.hex_b7.hex_0f.Thm_GlobalTheory_CompanionTheory_BasePsi_Test_psiA_isTest
-- name    : GlobalTheory.CompanionTheory.BasePsi.Test.psiA_isTest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:49:23.344519+00:00
-- url     : https://prove2.me/theorems/b70fc613-eca3-5754-8192-490aa82db222
-- title:
--   Test: psi A is Test
-- statement:
--   The Test construction uses the psi A is Test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePlaceCutoffContinuousCompactSupport.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinitePlaceCutoffContinuousCompactSupport.lean#L10-L39

import Mathlib
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_b1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceCutoffContinuousCompactSupport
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasePsi GlobalTheory.CompanionTheory.BasePsi.Test

theorem GlobalTheory.CompanionTheory.BasePsi.Test.psiA_isTest : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ) (a : (AF F)ˣ), (∀ v ∈ S, Continuous (g v) ∧ HasCompactSupport (g v)) →
    ∀ v : HeightOneSpectrum (𝓞 F), Continuous (psiA S g a v) ∧ HasCompactSupport (psiA S g a v) := by sorry
