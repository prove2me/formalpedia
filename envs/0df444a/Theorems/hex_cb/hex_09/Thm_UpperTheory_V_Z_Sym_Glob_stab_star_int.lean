-- Prove2me | Theorems.hex_cb.hex_09.Thm_UpperTheory_V_Z_Sym_Glob_stab_star_int
-- name    : UpperTheory.V.Z.Sym.Glob.stab_star_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:09.235067+00:00
-- url     : https://prove2.me/theorems/cb09170b-e70a-507c-8528-dd9aff2765b1
-- title:
--   Glob: stab star int
-- statement:
--   The Glob construction uses the stab star int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L12-L19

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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ : K}

theorem UpperTheory.V.Z.Sym.Glob.stab_star_int {x : Lsq K Δ} (h : IsIntegral O x) : IsIntegral O (star x) := by sorry
