-- Prove2me | Theorems.hex_a2.hex_09.Thm_GlobalTheory_adjoinRoot_X_pow_sub_C_uniformizer_isDomain
-- name    : GlobalTheory.adjoinRoot_X_pow_sub_C_uniformizer_isDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:16.670379+00:00
-- url     : https://prove2.me/theorems/a20968c9-53cb-4d7a-a13e-b6986147aa51
-- title:
--   Global Theory: adjoin Root X pow sub C uniformizer is Domain
-- statement:
--   The Global Theory construction uses the adjoin Root X pow sub C uniformizer is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootXPowSubUniformizerIsDomain.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootXPowSubUniformizerIsDomain.lean#L10-L34

import Mathlib
import Definitions.hex_e2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootXPowSubUniformizerIsDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
open Polynomial

theorem GlobalTheory.adjoinRoot_X_pow_sub_C_uniformizer_isDomain :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (π : R) (e : ℕ),
      Irreducible π → 0 < e → IsDomain (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R)) := by sorry
