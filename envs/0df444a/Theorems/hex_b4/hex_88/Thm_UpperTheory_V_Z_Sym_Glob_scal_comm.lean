-- Prove2me | Theorems.hex_b4.hex_88.Thm_UpperTheory_V_Z_Sym_Glob_scal_comm
-- name    : UpperTheory.V.Z.Sym.Glob.scal_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:25:21.355206+00:00
-- url     : https://prove2.me/theorems/b488ec61-c92a-5015-a1fa-fcc1e38d32f2
-- title:
--   Glob: scal comm
-- statement:
--   The Glob construction uses the scal comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/MemCenterSupExistsScalarMul.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/MemCenterSupExistsScalarMul.lean#L17-L21

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_32.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzdLaw
import Definitions.hex_37.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_MemCenterSupExistsScalarMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Z.Sym.Loc QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {K K' : Type} [Field K] [Field K'] {Δ τ : K}

theorem UpperTheory.V.Z.Sym.Glob.scal_comm {z : Kˣ} {s : DX Δ} (h : IsScal z s) (y : DX Δ) : s * y = y * s := by sorry
