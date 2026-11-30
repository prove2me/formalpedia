-- Prove2me | Theorems.hex_d0.hex_f6.Thm_UpperTheory_V_Z_Sym_Glob_exG_nonsq
-- name    : UpperTheory.V.Z.Sym.Glob.exG_nonsq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:22:30.597131+00:00
-- url     : https://prove2.me/theorems/d0f6f7b1-7b6c-50b1-b2b8-9352e220d1e7
-- title:
--   Glob: ex G nonsq
-- statement:
--   The Glob construction uses the ex G nonsq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/ExGLand.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/ExGLand.lean#L14-L21

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_4d.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_ExGLand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.V.Z.Sym.Glob.exG_nonsq {Δ : F} (hΔ : ∀ σ : F →+* ℝ, σ Δ < 0) : ∀ r : F, r ^ 2 ≠ Δ + 0 * r := by sorry
