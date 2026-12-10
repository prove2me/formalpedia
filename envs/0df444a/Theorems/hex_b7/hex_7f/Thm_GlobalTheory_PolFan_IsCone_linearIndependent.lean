-- Prove2me | Theorems.hex_b7.hex_7f.Thm_GlobalTheory_PolFan_IsCone_linearIndependent
-- name    : GlobalTheory.PolFan.IsCone.linearIndependent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:42:17.434145+00:00
-- url     : https://prove2.me/theorems/b77feb46-167d-5eab-9d7d-d587541003a4
-- title:
--   Is Cone: linear Independent
-- statement:
--   The Is Cone construction uses the linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SumMulEqZeroOfSumToReal.lean#L342-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SumMulEqZeroOfSumToReal.lean#L342-L343

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_48.hex_a7.Thm_GlobalTheory_Toroidal_IsPartOfBasis_linearIndependent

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
variable {bar φ}
open GlobalTheory.PolFan.IsCone
variable {γ : Fin m → LinearMap.BilinForm ℤ X}

theorem GlobalTheory.PolFan.IsCone.linearIndependent (h : IsCone bar φ γ) : LinearIndependent ℤ γ := by sorry
