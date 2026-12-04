-- Prove2me | Theorems.hex_87.hex_8f.Thm_GlobalTheory_T_ker_fontaineTheta_eq_span_of_distinguished
-- name    : GlobalTheory.T.ker_fontaineTheta_eq_span_of_distinguished
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:59.76142+00:00
-- url     : https://prove2.me/theorems/878ffdf1-0076-5662-bb53-473fef49f8e7
-- title:
--   T: ker fontaine Theta eq span of distinguished
-- statement:
--   The T construction uses the ker fontaine Theta eq span of distinguished property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerFontaineThetaEqSpanOfDistinguishedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerFontaineThetaEqSpanOfDistinguishedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ef.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguished
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguishedStatement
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

theorem GlobalTheory.T.ker_fontaineTheta_eq_span_of_distinguished : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R], IsSMulRegular R (p : R) → ∀ ξ : WittVector p (PreTilt R p), fontaineTheta R p ξ = 0 → (∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → WittVector.constantCoeff ξ ∣ c) → RingHom.ker (fontaineTheta R p) = Ideal.span {ξ} := by sorry
