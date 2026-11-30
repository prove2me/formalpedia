-- Prove2me | Theorems.hex_8e.hex_77.Thm_GlobalTheory_PDA_isPreDP_dpow
-- name    : GlobalTheory.PDA.isPreDP_dpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:45.313978+00:00
-- url     : https://prove2.me/theorems/8e7769e3-f8ba-59e8-9aa2-da2c8a297c98
-- title:
--   PDA: is Pre DP dpow
-- statement:
--   The PDA construction uses the is Pre DP dpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L30-L32

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.PDA.isPreDP_dpow (δ : DividedPowers J) : IsPreDP J δ.dpow := by sorry
