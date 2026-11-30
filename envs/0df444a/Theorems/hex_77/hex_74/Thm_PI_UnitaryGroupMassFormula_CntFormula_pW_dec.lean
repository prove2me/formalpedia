-- Prove2me | Theorems.hex_77.hex_74.Thm_PI_UnitaryGroupMassFormula_CntFormula_pW_dec
-- name    : PI.UnitaryGroupMassFormula.CntFormula.pW_dec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:55:21.906626+00:00
-- url     : https://prove2.me/theorems/7774b363-8e93-59e6-bc5c-d2ffe9288cba
-- title:
--   Cnt Formula: p W dec
-- statement:
--   The Cnt Formula construction uses the p W dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepFin.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OFRepFin.lean#L30-L34

import Mathlib
import Definitions.hex_b7.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnipotentIntegralPreservesLattice
import Definitions.hex_e8.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.pW_dec (D : Formalism.BasicNotions.D7) (v : (VS D).V) :
    v = pW D v + ∑ a, (VS D).hT (D.sp.hypF a) v • D.sp.hypE a + ∑ a, (VS D).hT (D.sp.hypE a) v • D.sp.hypF a
      - ((VS D).hT D.sp.zm v / (D.sp.T : D.host.E)) • D.sp.zm := by sorry
