-- Prove2me | Theorems.hex_9d.hex_57.Thm_P2M_PIW_NormChiNBi_fmat_mul_inv__26628b995041
-- name    : P2M_PIW_NormChiNBi_fmat_mul_inv__26628b995041
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:30.950851+00:00
-- url     : https://prove2.me/theorems/9d57d56c-7b6b-5ffd-bb24-76883fcff3ea
-- title:
--   P2 M PIW Norm Chi NBi fmat mul inv  26628b995041: P2 M PIW Norm Chi NBi fmat mul inv  26628b995041
-- statement:
--   The P2 M PIW Norm Chi NBi fmat mul inv  26628b995041 construction uses the P2 M PIW Norm Chi NBi fmat mul inv  26628b995041 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L17-L19

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)

theorem P2M_PIW_NormChiNBi_fmat_mul_inv__26628b995041 (a : I.Gf) : I.fmat a * I.fmat a⁻¹ = 1 := by sorry

alias «PIW».«NormChiNBi».«fmat_mul_inv'» := P2M_PIW_NormChiNBi_fmat_mul_inv__26628b995041
