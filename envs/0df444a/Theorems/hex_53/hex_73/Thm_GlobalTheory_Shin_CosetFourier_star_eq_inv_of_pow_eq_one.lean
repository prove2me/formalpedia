-- Prove2me | Theorems.hex_53.hex_73.Thm_GlobalTheory_Shin_CosetFourier_star_eq_inv_of_pow_eq_one
-- name    : GlobalTheory.Shin.CosetFourier.star_eq_inv_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:09:08.285799+00:00
-- url     : https://prove2.me/theorems/5373159e-5d63-411d-a2da-5790646d0e27
-- title:
--   Coset Fourier: star eq inv of pow eq one
-- statement:
--   The Coset Fourier construction uses the star eq inv of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierSumsCosetsSemidirectCyclic.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierSumsCosetsSemidirectCyclic.lean#L7-L12

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierSumsCosetsSemidirectCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.CosetFourier

theorem GlobalTheory.Shin.CosetFourier.star_eq_inv_of_pow_eq_one {w : ℂ} {n : ℕ} (hn : n ≠ 0) (hw : w ^ n = 1) :
    star w = w⁻¹ := by sorry
