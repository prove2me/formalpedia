-- Prove2me | Theorems.hex_5c.hex_41.Thm_GlobalTheory_CompanionTheory_HalfInt_term_le
-- name    : GlobalTheory.CompanionTheory.HalfInt.term_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:49.218808+00:00
-- url     : https://prove2.me/theorems/5c41f2f9-d9eb-5fdc-83ca-8ca9c1ac9067
-- title:
--   Half Int: term le
-- statement:
--   The Half Int construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L235-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L235-L250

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

theorem GlobalTheory.CompanionTheory.HalfInt.term_le (hN : N2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ} (hn : n ≠ 0) {p : ℕ}
    (hp : p.Prime) (hpM : ¬ p ∣ M) {s : ℂ} (hs : s ∈ HP (1 / 4)) (j : ℕ) :
    ‖(NN n (p ^ j) : ℂ) * (c (p : ZMod M) * (p : ℂ) ^ (-s)) ^ j‖ ≤
      2 * (p : ℝ) ^ n.natAbs.factorization p * r0 ^ j := by sorry
