-- Prove2me | Theorems.hex_97.hex_5d.Thm_GlobalTheory_ker_fontaineTheta_eq_span_of_dvd
-- name    : GlobalTheory.ker_fontaineTheta_eq_span_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:43.403931+00:00
-- url     : https://prove2.me/theorems/975df11b-38f2-567e-8b1b-1d22c75b1e9e
-- title:
--   Global Theory: ker fontaine Theta eq span of dvd
-- statement:
--   The Global Theory construction uses the ker fontaine Theta eq span of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerFontaineThetaEqSpanOfDistinguished.lean#L50-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerFontaineThetaEqSpanOfDistinguished.lean#L50-L78

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_ef.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
noncomputable section
open GlobalTheory

theorem GlobalTheory.ker_fontaineTheta_eq_span_of_dvd : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R], IsSMulRegular R (p : R) →
    ∀ ξ : WittVector p (PreTilt R p), fontaineTheta R p ξ = 0 →
    (∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → WittVector.constantCoeff ξ ∣ c) →
    RingHom.ker (fontaineTheta R p) = Ideal.span {ξ} := by sorry
