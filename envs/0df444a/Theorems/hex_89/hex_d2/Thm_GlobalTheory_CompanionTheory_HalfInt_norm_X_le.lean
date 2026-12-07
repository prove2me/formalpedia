-- Prove2me | Theorems.hex_89.hex_d2.Thm_GlobalTheory_CompanionTheory_HalfInt_norm_X_le
-- name    : GlobalTheory.CompanionTheory.HalfInt.norm_X_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:43.270067+00:00
-- url     : https://prove2.me/theorems/89d26687-cffd-56e1-a268-518aeab1f68f
-- title:
--   Half Int: norm X le
-- statement:
--   The Half Int construction uses the norm X le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L156-L159

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}

theorem GlobalTheory.CompanionTheory.HalfInt.norm_X_le (c : DirichletCharacter ℂ M) {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ‖c (p : ZMod M) * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by sorry
