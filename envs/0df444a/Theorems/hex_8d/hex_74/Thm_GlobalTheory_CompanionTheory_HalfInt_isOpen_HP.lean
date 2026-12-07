-- Prove2me | Theorems.hex_8d.hex_74.Thm_GlobalTheory_CompanionTheory_HalfInt_isOpen_HP
-- name    : GlobalTheory.CompanionTheory.HalfInt.isOpen_HP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:52.644625+00:00
-- url     : https://prove2.me/theorems/8d74d395-2e9b-5a20-bee7-d1d69f04169d
-- title:
--   Half Int: is Open HP
-- statement:
--   The Half Int construction uses the is Open HP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L252-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharpolyFactorCoeffZeroValuationEqProd.lean#L252-L253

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

theorem GlobalTheory.CompanionTheory.HalfInt.isOpen_HP (a : ℝ) : IsOpen (HP a) := by sorry
