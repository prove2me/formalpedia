-- Prove2me | Theorems.hex_52.hex_db.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_T_mono
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.T_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:30.391134+00:00
-- url     : https://prove2.me/theorems/52db4bbe-ab1b-504c-be17-e0d8342be854
-- title:
--   Lemma HG: T mono
-- statement:
--   The Lemma HG construction uses the T mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L473-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L473-L480

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.T_mono (n : ℕ) (f : ℕ → ℕ) (H : ∀ i, i + 1 < n → f i < f (i + 1) ∨ f (i + 1) + 1 = f i)
    (i j : ℕ) (hij : i ≤ j) : j < n → f i + i ≤ f j + j := by sorry
