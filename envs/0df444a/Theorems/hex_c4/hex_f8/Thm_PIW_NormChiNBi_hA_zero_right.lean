-- Prove2me | Theorems.hex_c4.hex_f8.Thm_PIW_NormChiNBi_hA_zero_right
-- name    : PIW.NormChiNBi.hA_zero_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:22:28.999146+00:00
-- url     : https://prove2.me/theorems/c4f87d82-31e6-53cf-857a-c082a2673ba6
-- title:
--   Norm Chi NBi: h A zero right
-- statement:
--   The Norm Chi NBi construction uses the h A zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L66-L67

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

theorem PIW.NormChiNBi.hA_zero_right (x : VA I) : hA I x 0 = 0 := by sorry
