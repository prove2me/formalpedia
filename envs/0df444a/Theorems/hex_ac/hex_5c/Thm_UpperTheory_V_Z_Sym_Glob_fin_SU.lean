-- Prove2me | Theorems.hex_ac.hex_5c.Thm_UpperTheory_V_Z_Sym_Glob_fin_SU
-- name    : UpperTheory.V.Z.Sym.Glob.fin_SU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:22:43.093726+00:00
-- url     : https://prove2.me/theorems/ac5c6555-45eb-5461-bc21-0f895584ac8f
-- title:
--   Glob: fin SU
-- statement:
--   The Glob construction uses the fin SU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSStab.lean#L44-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSStab.lean#L44-L87

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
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
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}

theorem UpperTheory.V.Z.Sym.Glob.fin_SU [IsTotallyReal F] (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (n : ℕ) (hn : n ≠ 0) :
    {γ : SU Δ | ∀ (v : Pl F) i j, IsIntegral (Ov v) ((n : Lsq (Kv v) (cv v Δ)) * lmap (cv v) Δ (mt (γ : DX Δ) i j))}.Finite := by sorry
