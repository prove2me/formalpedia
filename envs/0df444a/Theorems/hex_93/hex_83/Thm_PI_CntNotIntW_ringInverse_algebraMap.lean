-- Prove2me | Theorems.hex_93.hex_83.Thm_PI_CntNotIntW_ringInverse_algebraMap
-- name    : PI.CntNotIntW.ringInverse_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:51.343266+00:00
-- url     : https://prove2.me/theorems/938305cb-1258-58bf-a0a6-4d47c4453b5b
-- title:
--   Cnt Not Int W: ring Inverse algebra Map
-- statement:
--   The Cnt Not Int W construction uses the ring Inverse algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseAlgebraMap.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseAlgebraMap.lean#L110-L113

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.ringInverse_algebraMap {A B : Type*} [Field A] [CommRing B] [Algebra A B] (y : A) (hy : y ≠ 0) :
    Ring.inverse (algebraMap A B y) = algebraMap A B y⁻¹ := by sorry
