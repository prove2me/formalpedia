-- Prove2me | Theorems.hex_4f.hex_15.Thm_P2M_Formalism_BasicNotions_Examples__exampleLevel_near_lower_b95255b3b16e
-- name    : P2M_Formalism_BasicNotions_Examples__exampleLevel_near_lower_b95255b3b16e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:34:41.589566+00:00
-- url     : https://prove2.me/theorems/4f159704-0cdf-4242-82f5-a303c940438c
-- title:
--   P2 M Formalism Basic Notions Examples  example Level near lower b95255b3b16e: P2 M Formalism Basic Notions Examples  example Level near lower b95255b3b16e
-- statement:
--   The P2 M Formalism Basic Notions Examples  example Level near lower b95255b3b16e construction uses the P2 M Formalism Basic Notions Examples  example Level near lower b95255b3b16e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L240-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L240-L250

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]

theorem P2M_Formalism_BasicNotions_Examples__exampleLevel_near_lower_b95255b3b16e :
    (atTExample Tau T (dstarOf T) (dstarOf_pos T)).Tstar ≤
        ((atTExample Tau T (dstarOf T) (dstarOf_pos T)).T : ℝ) ∧
      ((atTExample Tau T (dstarOf T) (dstarOf_pos T)).T : ℝ) ≤
        (1 + 1 / ((R0.f : ℝ) * R0.k)) * (atTExample Tau T (dstarOf T) (dstarOf_pos T)).Tstar := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exampleLevel_near_lower» := P2M_Formalism_BasicNotions_Examples__exampleLevel_near_lower_b95255b3b16e
