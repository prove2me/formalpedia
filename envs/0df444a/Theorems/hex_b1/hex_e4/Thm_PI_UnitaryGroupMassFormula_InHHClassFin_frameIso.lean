-- Prove2me | Theorems.hex_b1.hex_e4.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_frameIso
-- name    : PI.UnitaryGroupMassFormula.InHHClassFin.frameIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:21:03.364257+00:00
-- url     : https://prove2.me/theorems/b1e47cab-cb95-5cf9-95c7-0eb8c60d0255
-- title:
--   In HHClass Fin: frame Iso
-- statement:
--   The In HHClass Fin construction uses the frame Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/CTFromBlocks.lean#L311-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/CTFromBlocks.lean#L311-L313

import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Definitions.hex_67.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_CTFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}

theorem PI.UnitaryGroupMassFormula.InHHClassFin.frameIso : FrameIso := by sorry
