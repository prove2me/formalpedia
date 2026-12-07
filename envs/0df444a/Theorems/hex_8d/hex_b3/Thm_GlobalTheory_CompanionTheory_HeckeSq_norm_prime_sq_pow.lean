-- Prove2me | Theorems.hex_8d.hex_b3.Thm_GlobalTheory_CompanionTheory_HeckeSq_norm_prime_sq_pow
-- name    : GlobalTheory.CompanionTheory.HeckeSq.norm_prime_sq_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:12.452485+00:00
-- url     : https://prove2.me/theorems/8db3e896-6d8b-55f9-9104-44c1e966d157
-- title:
--   Hecke Sq: norm prime sq pow
-- statement:
--   The Hecke Sq construction uses the norm prime sq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSquareCoefficientLeDivisorBound.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSquareCoefficientLeDivisorBound.lean#L13-L31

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

theorem GlobalTheory.CompanionTheory.HeckeSq.norm_prime_sq_pow {k N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {p : ℕ} (hp : p.Prime)
    (hpN : ¬ p ∣ N) {α β : ℂ} (hm : α * β = χ p * (p : ℂ) ^ (k - 1)) (hn : ‖α‖ = ‖β‖)
    (hpow : ∀ j, a (p ^ j) = ∑ i ∈ Finset.range (j + 1), α ^ i * β ^ (j - i)) (j : ℕ) :
    ‖a (p ^ (2 * j))‖ ≤ ((2 * j + 1 : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ) ^ (k - 1) := by sorry
