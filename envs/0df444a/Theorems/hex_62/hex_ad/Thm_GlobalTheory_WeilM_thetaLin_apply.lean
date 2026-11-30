-- Prove2me | Theorems.hex_62.hex_ad.Thm_GlobalTheory_WeilM_thetaLin_apply
-- name    : GlobalTheory.WeilM.thetaLin_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:08:23.797467+00:00
-- url     : https://prove2.me/theorems/62ad29ca-8b52-5dad-a8b4-2378a383c7b0
-- title:
--   Weil M: theta Lin apply
-- statement:
--   The Weil M construction uses the theta Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L240-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatMulIntegralOfIsCompact.lean#L240-L240

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
open GlobalTheory GlobalTheory.WeilM
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.WeilM.thetaLin_apply {κ : Type} [Fintype κ] (Φ : schA F κ) : thetaLin F κ Φ = thetaSum F Φ.1 := by sorry

attribute [defeq] GlobalTheory.WeilM.thetaLin_apply
