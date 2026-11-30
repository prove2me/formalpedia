-- Prove2me | Theorems.hex_a9.hex_02.Thm_GlobalTheory_EisCong_frc_mul
-- name    : GlobalTheory.EisCong.frc_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:35.672328+00:00
-- url     : https://prove2.me/theorems/a9022cee-294b-40ca-8ccf-9f228901c58f
-- title:
--   Eis Cong: frc mul
-- statement:
--   The Eis Cong construction uses the frc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeMulBernoulliMem.lean#L182-L187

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
omit [Fact p.Prime]

theorem GlobalTheory.EisCong.frc_mul {N : ℕ} (hN : 0 < N) (Q : ℕ) (x : ℤ) : frc (N * Q) (N * x) = ((x % (Q : ℤ) : ℤ) : ℚ) / Q := by sorry
