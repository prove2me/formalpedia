-- Prove2me | Theorems.hex_9b.hex_60.Thm_UpperTheory_V_Z_Sym_Glob_cls_abs
-- name    : UpperTheory.V.Z.Sym.Glob.cls_abs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:09:29.982632+00:00
-- url     : https://prove2.me/theorems/9b60808c-4f00-5dcf-ad9d-a020133c811c
-- title:
--   Glob: cls abs
-- statement:
--   The Glob construction uses the cls abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKAbs.lean#L146-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKAbs.lean#L146-L313

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_79.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob

theorem UpperTheory.V.Z.Sym.Glob.cls_abs {A M Γ G : Type} [Ring A] [CharZero A] [Ring M] [Group Γ] [Group G] (j : A →+* M) (R : Subring M)
    [Module.Finite ℤ (R.comap j)] (ι : Γ →* G) (σ : Γ →* A) (ρ : G →* M) (hι : ∀ γ, ρ (ι γ) = j (σ γ)) (U : Subgroup G)
    (hU : ∀ g, ρ g ∈ R → ρ g⁻¹ ∈ R → g ∈ U) (hσ : ∀ y ∈ R.comap j, y ≠ 0 → ∃ γ, σ γ = y)
    (hap : ∀ m ∈ R, ∀ n : ℕ, n ≠ 0 → ∃ x ∈ R.comap j, ∃ r ∈ R, m = j x + (n : M) * r)
    (hden : ∀ g, ∃ n : ℕ, n ≠ 0 ∧ (n : M) * ρ g ∈ R) :
    ∃ S : Finset G, ∀ g, ∃ γ, ∃ s ∈ S, ∃ u ∈ U, g = ι γ * s * u := by sorry
