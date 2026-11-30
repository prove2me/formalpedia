-- Prove2me | Theorems.hex_9a.hex_7d.Thm_GlobalTheory_Eis_cosetSum_mul_right
-- name    : GlobalTheory.Eis.cosetSum_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:28:01.596129+00:00
-- url     : https://prove2.me/theorems/9a7dddbc-1369-51a2-9c39-60b94ced3510
-- title:
--   Eis: coset Sum mul right
-- statement:
--   The Eis construction uses the coset Sum mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AnalyticOnNhdTsumNpow.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/AnalyticOnNhdTsumNpow.lean#L46-L47

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal
open Filter Topology Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
variable {G : Type} [Group G] (P Γ : Subgroup G)
variable {P Γ} {X : Type} {Φ Ψ : G → ℂ} {g : G}

theorem GlobalTheory.Eis.cosetSum_mul_right (Φ : G → ℂ) (k g : G) : cosetSum P Γ (fun x => Φ (x * k)) g = cosetSum P Γ Φ (g * k) := by sorry
