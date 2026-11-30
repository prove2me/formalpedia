-- Prove2me | Theorems.hex_6f.hex_9b.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_harm_of_perm
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.harm_of_perm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:20.895307+00:00
-- url     : https://prove2.me/theorems/6f9b7135-b517-59f0-9a22-3aace1f79e02
-- title:
--   Lemma HG: harm of perm
-- statement:
--   The Lemma HG construction uses the harm of perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L548-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L548-L708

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

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.harm_of_perm (lam : Fin n → ℤ) (hl : Antitone lam) (ν : Fin n → ℤ) (hν : Antitone ν)
    (π : Equiv.Perm (Fin n))
    (h : ∀ b, ν b = 2 * lam (π b) + ((n : ℤ) - 1) - ((π b : ℕ) : ℤ) - ((b : ℕ) : ℤ)) :
    ν ∈ harmZ lam := by sorry
