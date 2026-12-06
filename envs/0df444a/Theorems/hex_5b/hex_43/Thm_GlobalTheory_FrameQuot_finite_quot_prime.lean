-- Prove2me | Theorems.hex_5b.hex_43.Thm_GlobalTheory_FrameQuot_finite_quot_prime
-- name    : GlobalTheory.FrameQuot.finite_quot_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:54:22.105471+00:00
-- url     : https://prove2.me/theorems/5b437966-6919-5456-a61c-73e7ae47f164
-- title:
--   Frame Quot: finite quot prime
-- statement:
--   The Frame Quot construction uses the finite quot prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFrameCoeffRingQuotientPrime.lean#L10-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFrameCoeffRingQuotientPrime.lean#L10-L42

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_98.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFrameCoeffRingQuotientPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.FrameQuot

theorem GlobalTheory.FrameQuot.finite_quot_prime (l : ℕ) [Fact l.Prime] (ι : Type) (N : ℕ) (F : Frame l ι N) (hF : F.Ok) :
    Finite (F.O ⧸ Ideal.span {((l : ℕ) : F.O)}) := by sorry
