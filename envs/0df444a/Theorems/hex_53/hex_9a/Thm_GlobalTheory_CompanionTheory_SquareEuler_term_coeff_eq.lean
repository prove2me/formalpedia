-- Prove2me | Theorems.hex_53.hex_9a.Thm_GlobalTheory_CompanionTheory_SquareEuler_term_coeff_eq
-- name    : GlobalTheory.CompanionTheory.SquareEuler.term_coeff_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:03.01429+00:00
-- url     : https://prove2.me/theorems/539a4aae-ced8-5298-a46c-05d503421097
-- title:
--   Square Euler: term coeff eq
-- statement:
--   The Square Euler construction uses the term coeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareEuler.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareEuler.lean#L9-L23

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
import Definitions.hex_09.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S LSeries
open scoped LSeries.notation ArithmeticFunction.Moebius
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareEuler

theorem GlobalTheory.CompanionTheory.SquareEuler.term_coeff_eq (h1 : N1) {M : ℕ} (c : DirichletCharacter ℂ M) (n : ℤ) (s : ℂ) (d : ℕ) :
    c (d : ZMod M) * RR n d * (d : ℂ) ^ (-(s + 1)) =
      LSeries.term (↗c * ((↗μ : ℕ → ℂ) ⍟ (fun e => (NN n e : ℂ)))) s d := by sorry
