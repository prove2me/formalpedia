-- Prove2me | Theorems.hex_8e.hex_20.Thm_GlobalTheory_SteinFibre_ord_eq_zero_of_under_eq_bot
-- name    : GlobalTheory.SteinFibre.ord_eq_zero_of_under_eq_bot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:14:01.144973+00:00
-- url     : https://prove2.me/theorems/8e20ac4d-a299-4d85-ab23-906c2991a268
-- title:
--   Stein Fibre: ord eq zero of under eq bot
-- statement:
--   The Stein Fibre construction uses the ord eq zero of under eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdEqZeroOfUnderEqBot.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdEqZeroOfUnderEqBot.lean#L29-L43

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

theorem GlobalTheory.SteinFibre.ord_eq_zero_of_under_eq_bot {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] (z : X)
    (a : Γ(X, ⊤)) (hz : under z = ⊥) (ha : a ≠ 0) :
    Scheme.ord (algebraMap Γ(X, ⊤) X.functionField a) z = 0 := by sorry
