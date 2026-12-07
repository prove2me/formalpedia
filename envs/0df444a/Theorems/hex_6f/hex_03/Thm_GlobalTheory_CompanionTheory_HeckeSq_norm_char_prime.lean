-- Prove2me | Theorems.hex_6f.hex_03.Thm_GlobalTheory_CompanionTheory_HeckeSq_norm_char_prime
-- name    : GlobalTheory.CompanionTheory.HeckeSq.norm_char_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:06.466729+00:00
-- url     : https://prove2.me/theorems/6f03bc64-3c1c-5e65-ac27-60e27e84cde5
-- title:
--   Hecke Sq: norm char prime
-- statement:
--   The Hecke Sq construction uses the norm char prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSquareCoefficientLeDivisorBound.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSquareCoefficientLeDivisorBound.lean#L6-L11

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSquareCoefficientLeDivisorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeSq

theorem GlobalTheory.CompanionTheory.HeckeSq.norm_char_prime {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ‖χ (p : ZMod N)‖ = 1 := by sorry
