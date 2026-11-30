-- Prove2me | Theorems.hex_a0.hex_52.Thm_GlobalTheory_KZ_FinLev_germ_ne_zero
-- name    : GlobalTheory.KZ.FinLev.germ_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:07:47.450208+00:00
-- url     : https://prove2.me/theorems/a05205f0-40cb-5c4c-8ce4-960b91af8f99
-- title:
--   Fin Lev: germ ne zero
-- statement:
--   The Fin Lev construction uses the germ ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerUnitsFiniteModPowersAtLevel.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerUnitsFiniteModPowersAtLevel.lean#L58-L61

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev

theorem GlobalTheory.KZ.FinLev.germ_ne_zero {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a Hs) {z₀ : ℂ} (hz₀ : z₀ ∈ Hs) (h : a z₀ ≠ 0) :
    (a : Mero) ≠ 0 := by sorry
