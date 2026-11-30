-- Prove2me | Theorems.hex_9e.hex_ed.Thm_UpperTheory_V_Z_Sym_Glob_exG_norm
-- name    : UpperTheory.V.Z.Sym.Glob.exG_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:21:32.829307+00:00
-- url     : https://prove2.me/theorems/9eede2f4-03dc-51b0-966f-2446f71b69aa
-- title:
--   Glob: ex G norm
-- statement:
--   The Glob construction uses the ex G norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/ExGModel.lean#L118-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/ExGModel.lean#L118-L148

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_d8.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_ExGModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open Loc
variable {K : Type} [Field K] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Glob.exG_norm [CharZero K] {c : K} {d m : EL Δ τ} (h : IsDat c d m) :
    ∃ y : Lsq K Δ, algebraMap K (Lsq K Δ) (2 + τ) * QuadraticAlgebra.norm m = y * star y := by sorry
