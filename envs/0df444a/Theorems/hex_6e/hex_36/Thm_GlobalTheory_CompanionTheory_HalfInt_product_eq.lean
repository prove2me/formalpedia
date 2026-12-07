-- Prove2me | Theorems.hex_6e.hex_36.Thm_GlobalTheory_CompanionTheory_HalfInt_product_eq
-- name    : GlobalTheory.CompanionTheory.HalfInt.product_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:37.260776+00:00
-- url     : https://prove2.me/theorems/6e36dd73-3320-5029-b816-abf67c1825c1
-- title:
--   Half Int: product eq
-- statement:
--   The Half Int construction uses the product eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L346-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L346-L380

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

theorem GlobalTheory.CompanionTheory.HalfInt.product_eq (hN : N2) (hA : A2) [NeZero M] (h2 : 2 ∣ M) (c : DirichletCharacter ℂ M) {n : ℤ}
    (hn : n ≠ 0) {s : ℂ} (hs : 2 < s.re) :
    DirichletCharacter.LFunction (c ^ 2) (2 * s) * Dn c n s =
      LSeries (tw c n) s * ∏ p ∈ n.natAbs.primeFactors, Qp c n p s := by sorry
