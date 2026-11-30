-- Prove2me | Theorems.hex_c8.hex_77.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_ivt
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.ivt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:20.566061+00:00
-- url     : https://prove2.me/theorems/c8774f9c-583b-5d7f-8841-92cb7f06c56a
-- title:
--   Lemma HG: ivt
-- statement:
--   The Lemma HG construction uses the ivt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L402-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L402-L415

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

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.ivt (f : ℕ → ℤ) (c : ℕ) (t : ℤ) (h1 : t ≤ f c) : ∀ d, c ≤ d →
    (∀ i, c ≤ i → i < d → f i - 1 ≤ f (i + 1)) → f d ≤ t → ∃ i, c ≤ i ∧ i ≤ d ∧ f i = t := by sorry
