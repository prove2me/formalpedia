-- Prove2me | Theorems.hex_9b.hex_2b.Thm_GlobalTheory_PolFan_evalR_pullR
-- name    : GlobalTheory.PolFan.evalR_pullR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:36:50.802565+00:00
-- url     : https://prove2.me/theorems/9b2b0c0a-3602-5457-b76a-a09db626d84f
-- title:
--   Pol Fan: eval R pull R
-- statement:
--   The Pol Fan construction uses the eval R pull R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SumMulEqZeroOfSumToReal.lean#L244-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SumMulEqZeroOfSumToReal.lean#L244-L245

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
  {X₁ : Type} [AddCommGroup X₁] [Module O X₁] [Module.Finite O X₁] {m m' : ℕ}

theorem GlobalTheory.PolFan.evalR_pullR {r : X →ₗ[O] X₁} (hr : Function.Surjective r) (B : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ) :
    evalR φ (pullR r B) = evalR φ B := by sorry
