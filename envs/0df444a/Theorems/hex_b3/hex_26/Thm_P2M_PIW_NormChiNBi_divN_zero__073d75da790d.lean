-- Prove2me | Theorems.hex_b3.hex_26.Thm_P2M_PIW_NormChiNBi_divN_zero__073d75da790d
-- name    : P2M_PIW_NormChiNBi_divN_zero__073d75da790d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:24.864151+00:00
-- url     : https://prove2.me/theorems/b326c6c5-fbe0-5a0a-999a-861032482389
-- title:
--   P2 M PIW Norm Chi NBi div N zero  073d75da790d: P2 M PIW Norm Chi NBi div N zero  073d75da790d
-- statement:
--   The P2 M PIW Norm Chi NBi div N zero  073d75da790d construction uses the P2 M PIW Norm Chi NBi div N zero  073d75da790d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L204-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L204-L205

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

theorem P2M_PIW_NormChiNBi_divN_zero__073d75da790d (x : I.E ⊗[I.F] Af I.F) : divN I 0 x = 0 := by sorry

alias «PIW».«NormChiNBi».«divN_zero'» := P2M_PIW_NormChiNBi_divN_zero__073d75da790d
