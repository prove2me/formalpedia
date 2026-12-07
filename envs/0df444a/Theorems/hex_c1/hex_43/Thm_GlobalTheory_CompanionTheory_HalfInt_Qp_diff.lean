-- Prove2me | Theorems.hex_c1.hex_43.Thm_GlobalTheory_CompanionTheory_HalfInt_Qp_diff
-- name    : GlobalTheory.CompanionTheory.HalfInt.Qp_diff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:16.271265+00:00
-- url     : https://prove2.me/theorems/c143ca88-b5ed-589f-b7ca-81789803bc00
-- title:
--   Half Int: Qp diff
-- statement:
--   The Half Int construction uses the Qp diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L255-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L255-L282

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

theorem GlobalTheory.CompanionTheory.HalfInt.Qp_diff (hN : N2) (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ} (hn : n ≠ 0) {p : ℕ}
    (hp : p.Prime) : DifferentiableOn ℂ (Qp c n p) (HP (1 / 4)) := by sorry
