-- Prove2me | Theorems.hex_c7.hex_a3.Thm_GlobalTheory_T_tilt_untilt_divides_pow
-- name    : GlobalTheory.T.tilt_untilt_divides_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:47.799603+00:00
-- url     : https://prove2.me/theorems/c7a32347-12e4-5680-b07c-274cd62a2ba9
-- title:
--   T: tilt untilt divides pow
-- statement:
--   The T construction uses the tilt untilt divides pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltUntiltDividesPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltUntiltDividesPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPow
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_81.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tilt_untilt_divides_pow : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R], IsSMulRegular R (p : R) → ∀ (pflat f : PreTilt R p), PreTilt.untilt pflat = (p : R) → (∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → pflat ∣ c) → Associated ((PreTilt.untilt f - 1) ^ (p * (p - 1))) (p : R) → ∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → (f ^ p - 1) ^ (p - 1) ∣ c := by sorry
