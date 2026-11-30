-- Prove2me | Theorems.hex_c8.hex_ec.Thm_UpperTheory_V_Z_Sym_Glob_stab_den
-- name    : UpperTheory.V.Z.Sym.Glob.stab_den
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:22:09.198023+00:00
-- url     : https://prove2.me/theorems/c8ece07f-bf7d-58bf-b1db-3341881d5190
-- title:
--   Glob: stab den
-- statement:
--   The Glob construction uses the stab den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L129-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L129-L153

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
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
variable {F : Type} [Field F] [NumberField F] {Δ : F}

theorem UpperTheory.V.Z.Sym.Glob.stab_den {J : Type} [Finite J] (x : J → ∀ v : Pl F, Lsq (Kv v) (cv v Δ))
    (h : ∀ᶠ v in Filter.cofinite, ∀ j, IsIntegral (Ov v) (x j v)) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ j v, IsIntegral (Ov v) (cv v (N : F) • x j v) := by sorry
