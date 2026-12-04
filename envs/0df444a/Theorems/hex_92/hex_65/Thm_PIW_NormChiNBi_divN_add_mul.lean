-- Prove2me | Theorems.hex_92.hex_65.Thm_PIW_NormChiNBi_divN_add_mul
-- name    : PIW.NormChiNBi.divN_add_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:29.127223+00:00
-- url     : https://prove2.me/theorems/92652a2e-2a1e-50a7-8096-5d02f40532fa
-- title:
--   Norm Chi NBi: div N add mul
-- statement:
--   The Norm Chi NBi construction uses the div N add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L207-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L207-L213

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

theorem PIW.NormChiNBi.divN_add_mul {g : ℕ} (hg : g ≠ 0) (x t : I.E ⊗[I.F] Af I.F) :
    divN I g (x + (g : I.E ⊗[I.F] Af I.F) * t) = divN I g x + t := by sorry
