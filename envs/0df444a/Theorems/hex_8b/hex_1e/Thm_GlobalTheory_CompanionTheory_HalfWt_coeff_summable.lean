-- Prove2me | Theorems.hex_8b.hex_1e.Thm_GlobalTheory_CompanionTheory_HalfWt_coeff_summable
-- name    : GlobalTheory.CompanionTheory.HalfWt.coeff_summable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:24.191804+00:00
-- url     : https://prove2.me/theorems/8b1e1fd3-8d6b-5efa-84f9-b31ebe2cfb23
-- title:
--   Half Wt: coeff summable
-- statement:
--   The Half Wt construction uses the coeff summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L183-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L183-L234

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_a1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex Set
open scoped ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWt

theorem GlobalTheory.CompanionTheory.HalfWt.coeff_summable (k M ν : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M) (a : ℕ → ℂ) (C : ℝ) (ha0 : a 0 = 0)
    (han : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ ((k : ℝ) / 2)) (s : ℂ) (hs : 2 < s.re) :
    Summable fun n : ℕ => ‖2 * (ψ (n : ZMod M) * a (n ^ 2)) * (n : ℂ) ^ ν‖ /
      (4 * π * (n : ℝ) ^ 2) ^ (om k ν s - 1).re := by sorry
