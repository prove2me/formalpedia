-- Prove2me | Theorems.hex_6b.hex_12.Thm_GlobalTheory_CompanionTheory_HalfInt_norm_euler_factor_le_radius
-- name    : GlobalTheory.CompanionTheory.HalfInt.norm_euler_factor_le_radius
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:11.541685+00:00
-- url     : https://prove2.me/theorems/6b12382b-d155-5d4c-bb23-060a1b752b1c
-- title:
--   Half Int: norm euler factor le radius
-- statement:
--   The Half Int construction uses the norm euler factor le radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L225-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L225-L233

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

theorem GlobalTheory.CompanionTheory.HalfInt.norm_euler_factor_le_radius (c : DirichletCharacter ℂ M) {p : ℕ} (hp : 3 ≤ p) {s : ℂ} (hs : s ∈ HP (1 / 4)) :
    ‖c (p : ZMod M) * (p : ℂ) ^ (-s)‖ ≤ r0 := by sorry
