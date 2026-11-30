-- Prove2me | Theorems.hex_56.hex_1f.Thm_GlobalTheory_CompanionTheory_Centraliser_a1
-- name    : GlobalTheory.CompanionTheory.Centraliser.a1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:28:57.072088+00:00
-- url     : https://prove2.me/theorems/561fb4d3-f479-4e43-bc00-0b58b524098b
-- title:
--   Centraliser: a1
-- statement:
--   The Centraliser construction uses the a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SeparableNormCommuting.lean#L108-L117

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

theorem GlobalTheory.CompanionTheory.Centraliser.a1 : PositivityTheory.Rg.Tf.Loc.A1 := by sorry
