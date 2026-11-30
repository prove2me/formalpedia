-- Prove2me | Theorems.hex_59.hex_24.Thm_UpperTheory_V_Z_Sym_Glob_FK_det_qm
-- name    : UpperTheory.V.Z.Sym.Glob.FK.det_qm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:21:28.409147+00:00
-- url     : https://prove2.me/theorems/5924f56b-2dea-5965-b8d2-81d525dcbb78
-- title:
--   FK: det qm
-- statement:
--   The FK construction uses the det qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKLoc.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKLoc.lean#L50-L53

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}

theorem UpperTheory.V.Z.Sym.Glob.FK.det_qm (a b : Lsq K Δ) :
    (qm a b).det = algebraMap K (Lsq K Δ) (a.re ^ 2 - Δ * a.im ^ 2 + b.re ^ 2 - Δ * b.im ^ 2) := by sorry
