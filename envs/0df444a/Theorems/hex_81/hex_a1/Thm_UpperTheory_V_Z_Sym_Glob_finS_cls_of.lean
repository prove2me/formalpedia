-- Prove2me | Theorems.hex_81.hex_a1.Thm_UpperTheory_V_Z_Sym_Glob_finS_cls_of
-- name    : UpperTheory.V.Z.Sym.Glob.finS_cls_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:21:31.647886+00:00
-- url     : https://prove2.me/theorems/81a1f8e8-ccb8-552e-9131-049380057673
-- title:
--   Glob: fin S cls of
-- statement:
--   The Glob construction uses the fin S cls of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSUnit.lean#L205-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSUnit.lean#L205-L247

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
variable {F : Type} [Field F] [NumberField F] {Δ : F}

theorem UpperTheory.V.Z.Sym.Glob.finS_cls_of (D : Dat Δ) (ι : DX Δ →* DA Δ) (hι : IsIotaD ι)
    (hcls : ∃ Y : Finset (DA Δ), ∀ g, ∃ γ, ∃ y ∈ Y, ∃ k ∈ (rpg _ _).box (fun v : Pl F => KD (cv v Δ) (Ov v)), g = ι γ * y * k)
    (hU : D.U2.relIndex ((rpg _ _).box fun v : Pl F => KD (cv v Δ) (Ov v)) ≠ 0)
    {V : Type} [AddCommGroup V] [Module ℂ V] {ch : F → ℂ} {x : DA Δ} {B : Base (SU Δ) (SA Δ) V} (hB : D.IsBS ch x B) :
    ∃ S : Finset (SA Δ), ∀ g, ∃ γ, ∃ s ∈ S, ∃ u ∈ B.U, g = B.ι γ * s * u := by sorry
