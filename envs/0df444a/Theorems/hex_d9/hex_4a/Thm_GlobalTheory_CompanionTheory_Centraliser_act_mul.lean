-- Prove2me | Theorems.hex_d9.hex_4a.Thm_GlobalTheory_CompanionTheory_Centraliser_act_mul
-- name    : GlobalTheory.CompanionTheory.Centraliser.act_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:27.990871+00:00
-- url     : https://prove2.me/theorems/d94a93ef-e29c-5599-90b3-1e6236cd4d50
-- title:
--   Centraliser: act mul
-- statement:
--   The Centraliser construction uses the act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L11-L13

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_a1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqPowOfIrreducible
import Definitions.hex_56.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeparableNormCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Centraliser
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Centraliser.act_mul (γ : Matrix (Fin n) (Fin n) K) (a b : K[X]) (v : Fin n → K) :
    (aeval γ (a * b)).mulVec v = (aeval γ a).mulVec ((aeval γ b).mulVec v) := by sorry
