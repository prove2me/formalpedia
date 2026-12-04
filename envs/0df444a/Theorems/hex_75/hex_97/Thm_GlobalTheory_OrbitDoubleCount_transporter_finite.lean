-- Prove2me | Theorems.hex_75.hex_97.Thm_GlobalTheory_OrbitDoubleCount_transporter_finite
-- name    : GlobalTheory.OrbitDoubleCount.transporter_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:28.096958+00:00
-- url     : https://prove2.me/theorems/7597c24c-c65b-51ab-8663-bc43330675f5
-- title:
--   Orbit Double Count: transporter finite
-- statement:
--   The Orbit Double Count construction uses the transporter finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeightedFibreSumsEq.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeightedFibreSumsEq.lean#L23-L29

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightedFibreSumsEq
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.OrbitDoubleCount

theorem GlobalTheory.OrbitDoubleCount.transporter_finite {Γ Y : Type} [Group Γ] [MulAction Γ Y] (u v : Y)
    [Finite (MulAction.stabilizer Γ v)] : Finite {γ : Γ // γ • u = v} := by sorry
