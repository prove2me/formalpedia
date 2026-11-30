-- Prove2me | Theorems.hex_c2.hex_80.Thm_GlobalTheory_SteinFibre_mem_under_iff
-- name    : GlobalTheory.SteinFibre.mem_under_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:20:47.144417+00:00
-- url     : https://prove2.me/theorems/c2800a5d-c658-4dee-9075-e2461b39d543
-- title:
--   Stein Fibre: mem under iff
-- statement:
--   The Stein Fibre construction uses the mem under iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdEqZeroOfUnderEqBot.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdEqZeroOfUnderEqBot.lean#L13-L15

import Mathlib
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.SteinFibre

theorem GlobalTheory.SteinFibre.mem_under_iff {X : Scheme.{0}} (z : X) (a : Γ(X, ⊤)) :
    a ∈ under z ↔ ¬ IsUnit (X.presheaf.germ ⊤ z trivial a) := by sorry
