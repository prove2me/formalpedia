-- Prove2me | Theorems.hex_89.hex_10.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_cT_map
-- name    : PI.UnitaryGroupMassFormula.InHHClassFin.rt_cT_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:58:21.554312+00:00
-- url     : https://prove2.me/theorems/89102db4-9a27-55d5-bbc2-52ec850c524d
-- title:
--   In HHClass Fin: rt c T map
-- statement:
--   The In HHClass Fin construction uses the rt c T map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/RtUnitaryOf.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianClassFiniteness/RtUnitaryOf.lean#L47-L51

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_6a.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_RtUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin IsDedekindDomain
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin

theorem PI.UnitaryGroupMassFormula.InHHClassFin.rt_cT_map (I : Formalism.MainNotions.S.AutInst) {p q : Type} (M : Matrix p q I.E) :
    cT (sigR I.cm.sig (FiniteAdeleRing (𝓞 I.F) I.F)) (M.map (rtι I)) =
      (cT (starRingEnd I.E) M).map (rtι I) := by sorry
