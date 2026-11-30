-- Prove2me | Theorems.hex_d9.hex_fc.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_cnt_add
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.cnt_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:20.575538+00:00
-- url     : https://prove2.me/theorems/d9fc98c3-3e6d-5f6a-b18b-548562db4336
-- title:
--   Lemma HG: cnt add
-- statement:
--   The Lemma HG construction uses the cnt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L40-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L40-L59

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

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.cnt_add (S : Finset ℕ) {p q j : ℕ} (hpq : p ≤ q) (hqj : q ≤ j) :
    cnt S p q + cnt S q j = cnt S p j := by sorry
