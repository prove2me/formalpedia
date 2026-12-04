-- Prove2me | Theorems.hex_99.hex_1d.Thm_P2M_PIW_NormChiNBi_sigA_inclE__5ad49beb1da9
-- name    : P2M_PIW_NormChiNBi_sigA_inclE__5ad49beb1da9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:30.531898+00:00
-- url     : https://prove2.me/theorems/991d3f85-02a0-5a11-a6ea-922759d92f3f
-- title:
--   P2 M PIW Norm Chi NBi sig A incl E  5ad49beb1da9: P2 M PIW Norm Chi NBi sig A incl E  5ad49beb1da9
-- statement:
--   The P2 M PIW Norm Chi NBi sig A incl E  5ad49beb1da9 construction uses the P2 M PIW Norm Chi NBi sig A incl E  5ad49beb1da9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L96-L101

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

theorem P2M_PIW_NormChiNBi_sigA_inclE__5ad49beb1da9 (e : I.E) :
    sigA I (Formalism.UG.inclE (F := I.F) (Af I.F) e) = Formalism.UG.inclE (F := I.F) (Af I.F) (starRingEnd I.E e) := by sorry

alias «PIW».«NormChiNBi».«sigA_inclE'» := P2M_PIW_NormChiNBi_sigA_inclE__5ad49beb1da9
