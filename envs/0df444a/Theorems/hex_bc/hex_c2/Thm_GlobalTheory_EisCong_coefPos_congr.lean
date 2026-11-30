-- Prove2me | Theorems.hex_bc.hex_c2.Thm_GlobalTheory_EisCong_coefPos_congr
-- name    : GlobalTheory.EisCong.coefPos_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:53:38.93282+00:00
-- url     : https://prove2.me/theorems/bcc2f6c4-e85b-4364-b6ee-a7603aa25cce
-- title:
--   Eis Cong: coef Pos congr
-- statement:
--   The Eis Cong construction uses the coef Pos congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L274-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L274-L299

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EisCong.coefPos_congr {N : ℕ} (hN : 0 < N) (n k : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (N * p ^ n))
    (a a₂ : ℤ) (r : ℕ) :
    ∃ y ∈ pInt p K, (a : K) ^ k * coefPos 1 (N * p ^ n) ζ (N * a) a₂ r -
      (p : K) ^ (n * k) * coefPos (k + 1) (N * p ^ n) ζ (N * a) a₂ r = (p : K) ^ n * y := by sorry
