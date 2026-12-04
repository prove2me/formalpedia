-- Prove2me | Theorems.hex_82.hex_6a.Thm_GlobalTheory_WhitBump_psiFin_superDiag_eq_one_of_integral
-- name    : GlobalTheory.WhitBump.psiFin_superDiag_eq_one_of_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:25.155514+00:00
-- url     : https://prove2.me/theorems/826ab33a-2c39-5673-8f60-9729dedc4e2c
-- title:
--   Whit Bump: psi Fin super Diag eq one of integral
-- statement:
--   The Whit Bump construction uses the psi Fin super Diag eq one of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdelicCharFiniteSuperDiagonalSumIntegral.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardAdelicCharFiniteSuperDiagonalSumIntegral.lean#L7-L22

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_b9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharFiniteSuperDiagonalSumIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
open GlobalTheory GlobalTheory.WhitBump

theorem GlobalTheory.WhitBump.psiFin_superDiag_eq_one_of_integral : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ)
    (u : GL (Fin n) (Af E)), u ∈ GlobalTheory.SmGL.unipB (Af E) (Fin n) →
    u ∈ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n → psiFin (GlobalTheory.Whittaker.superDiag u) = 1 := by sorry
