-- Prove2me | Theorems.hex_aa.hex_44.Thm_UpperTheory_V_Z_Sym_Glob_su_abs
-- name    : UpperTheory.V.Z.Sym.Glob.su_abs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:21:17.168172+00:00
-- url     : https://prove2.me/theorems/aa44e81c-2903-5885-819b-20ff40bc8eec
-- title:
--   Glob: su abs
-- statement:
--   The Glob construction uses the su abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSUnit.lean#L17-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSUnit.lean#L17-L84

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_57.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix

theorem UpperTheory.V.Z.Sym.Glob.su_abs {Γ G X : Type} [Group Γ] [Group G] [Finite X] (ι : Γ →* G) (Γ₁ : Subgroup Γ) (N K U : Subgroup G) [hN : N.Normal]
    (h₁ : ∀ γ ∈ Γ₁, ι γ ∈ N) (hU : U.relIndex K ≠ 0)
    (hcls : ∃ Y : Finset G, ∀ g, ∃ γ, ∃ y ∈ Y, ∃ k ∈ K, g = ι γ * y * k) (x : G) (P : Γ → Prop) (c : Γ → X)
    (hP : ∀ γ, ∀ k ∈ K, ∀ y, ι γ * (y * k * y⁻¹) ∈ N → P γ)
    (hc : ∀ γ γ', P γ → P γ' → c γ = c γ' → ∃ z, ι z ∈ K ∧ ι z ∈ Subgroup.center G ∧ γ' * γ⁻¹ * z⁻¹ ∈ Γ₁) :
    ∃ S : Finset N, ∀ g : N, ∃ γ ∈ Γ₁, ∃ s ∈ S, ∃ u : N, x⁻¹ * u * x ∈ U ∧ (g : G) = ι γ * s * u := by sorry
