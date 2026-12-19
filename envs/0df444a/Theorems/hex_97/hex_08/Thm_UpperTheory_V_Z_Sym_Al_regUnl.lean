-- Prove2me | Theorems.hex_97.hex_08.Thm_UpperTheory_V_Z_Sym_Al_regUnl
-- name    : UpperTheory.V.Z.Sym.Al.regUnl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:30:17.32098+00:00
-- url     : https://prove2.me/theorems/97088464-3a4c-5b90-85d2-c2ab9bf3984b
-- title:
--   Al: reg Unl
-- statement:
--   The Al construction uses the reg Unl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/RegUnl.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/RegUnl.lean#L30-L67

import Definitions.hex_fa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_ContCoef
import Definitions.hex_03.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_RegUnl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL Formalism.BasicNotions
open UpperTheory.V.W (Plc Lp)
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.Al

theorem UpperTheory.V.Z.Sym.Al.regUnl :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a : kˣ →* ℂˣ), Reg a →
        ((∀ i, ∀ u ∈ Hi.Uo k, (![a, 1, a⁻¹] : Fin 3 → kˣ →* ℂˣ) i u = 1) ∧
          ∀ i i' : Fin 3, i ≠ i' → ![a, 1, a⁻¹] i ≠ ![a, 1, a⁻¹] i' ∧ ![a, 1, a⁻¹] i ≠ ![a, 1, a⁻¹] i' * absPow k 1) ∧
        ∀ ψ : Fin 2 → kˣ →* ℂˣ, ψ 0 / ψ 1 = a ^ 2 → ∀ i i', i ≠ i' → ψ i ≠ ψ i' ∧ ψ i ≠ ψ i' * absPow k 1 := by sorry
