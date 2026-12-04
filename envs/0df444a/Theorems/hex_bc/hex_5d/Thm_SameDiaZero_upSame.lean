-- Prove2me | Theorems.hex_bc.hex_5d.Thm_SameDiaZero_upSame
-- name    : SameDiaZero.upSame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:25.752507+00:00
-- url     : https://prove2.me/theorems/bc5d35df-933d-5a00-bc3b-3019a90e9d1d
-- title:
--   Same Dia Zero: up Same
-- statement:
--   The Same Dia Zero construction uses the up Same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnramifiedSameDiagonal/UpSame.lean#L155-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnramifiedSameDiagonal/UpSame.lean#L155-L265

import Definitions.hex_2c.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_UpFSame
import Definitions.hex_00.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaConj
import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
import Definitions.hex_b1.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_UpSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SameDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix CrossDiaZero
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

theorem SameDiaZero.upSame (T : Forms0 D u) : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.UpDiaSame0F T := by sorry
