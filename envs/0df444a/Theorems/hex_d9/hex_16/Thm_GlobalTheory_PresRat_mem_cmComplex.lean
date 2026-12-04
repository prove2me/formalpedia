-- Prove2me | Theorems.hex_d9.hex_16.Thm_GlobalTheory_PresRat_mem_cmComplex
-- name    : GlobalTheory.PresRat.mem_cmComplex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:16:10.595991+00:00
-- url     : https://prove2.me/theorems/d91617cb-7ca8-5340-bcad-962b87ddad07
-- title:
--   Pres Rat: mem cm Complex
-- statement:
--   The Pres Rat construction uses the mem cm Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemCmComplexOfPow.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemCmComplexOfPow.lean#L22-L28

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemCmComplexOfPow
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
noncomputable section
open GlobalTheory GlobalTheory.PresRat

theorem GlobalTheory.PresRat.mem_cmComplex {z : ℂ} : z ∈ cmComplex ↔ ∃ x : algebraicClosure ℚ ℂ, (x : ℂ) = z ∧
    ∀ τ : algebraicClosure ℚ ℂ →+* ℂ, τ (conjAlg x) = starRingEnd ℂ (τ x) := by sorry
