-- Prove2me | Theorems.hex_52.hex_66.Thm_PIW_NormChiNBi_hA_smul_left
-- name    : PIW.NormChiNBi.hA_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:22:02.321508+00:00
-- url     : https://prove2.me/theorems/52668bf2-d847-519f-9ab0-bb0ceb859ddc
-- title:
--   Norm Chi NBi: h A smul left
-- statement:
--   The Norm Chi NBi construction uses the h A smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterNormMatrixInverse/FmatMulInv.lean#L69-L71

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

theorem PIW.NormChiNBi.hA_smul_left (c : I.E ⊗[I.F] Af I.F) (x y : VA I) : hA I (c • x) y = sigA I c * hA I x y := by sorry
