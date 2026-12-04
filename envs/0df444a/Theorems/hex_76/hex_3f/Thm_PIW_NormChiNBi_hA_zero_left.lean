-- Prove2me | Theorems.hex_76.hex_3f.Thm_PIW_NormChiNBi_hA_zero_left
-- name    : PIW.NormChiNBi.hA_zero_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:26.529152+00:00
-- url     : https://prove2.me/theorems/763f8fc3-fe68-546a-bad3-77b5e86557d2
-- title:
--   Norm Chi NBi: h A zero left
-- statement:
--   The Norm Chi NBi construction uses the h A zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L63-L64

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

theorem PIW.NormChiNBi.hA_zero_left (y : VA I) : hA I 0 y = 0 := by sorry
