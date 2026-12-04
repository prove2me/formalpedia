-- Prove2me | Theorems.hex_d6.hex_f1.Thm_CrossDiaZero_crossDia0_of_forms0
-- name    : CrossDiaZero.crossDia0_of_forms0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:23:15.465759+00:00
-- url     : https://prove2.me/theorems/d6f10974-6177-5556-bf0b-884da328f81a
-- title:
--   Cross Dia Zero: cross Dia0 of forms0
-- statement:
--   The Cross Dia Zero construction uses the cross Dia0 of forms0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Development.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/Development.lean#L15-L17

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_d7.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.MainNotions.RT Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0

theorem CrossDiaZero.crossDia0_of_forms0 {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (hU : UpDiaMatch0F T)
    (hD : DnDiaMatch0F T) : CrossDia0 D u := by sorry
