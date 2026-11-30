-- Prove2me | Theorems.hex_7f.hex_6f.Thm_GlobalTheory_CompanionTheory_DilFam_Fam_zero
-- name    : GlobalTheory.CompanionTheory.DilFam.Fam_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:47:49.948552+00:00
-- url     : https://prove2.me/theorems/7f6feb84-dd12-5acf-9164-441037f275e0
-- title:
--   Dil Fam: Fam zero
-- statement:
--   The Dil Fam construction uses the Fam zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivGaussianExponentialAtZero.lean#L173-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivGaussianExponentialAtZero.lean#L173-L183

import Mathlib
import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_2b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivGaussianExponentialAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DilFam
variable {m n : ℕ}

theorem GlobalTheory.CompanionTheory.DilFam.Fam_zero (X : Fin n → ℝ) (v : Fin m → Fin n → ℂ) (P : PositivityTheory.Rg.Sw.PX m n) :
    Fam X v P 0 = PositivityTheory.Rg.Sw.evX P v * PositivityTheory.Rg.Sw.gs (2 * Real.pi) v := by sorry
