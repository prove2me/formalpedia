-- Prove2me | Theorems.hex_6b.hex_65.Thm_PI_AprimeInfW_expProdU_of_two
-- name    : PI.AprimeInfW.expProdU_of_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:39:37.572456+00:00
-- url     : https://prove2.me/theorems/6b654b0e-9fd6-5e2d-bc00-df67d6110a3e
-- title:
--   Aprime Inf W: exp Prod U of two
-- statement:
--   The Aprime Inf W construction uses the exp Prod U of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PsiSmoothHolds.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PsiSmoothHolds.lean#L134-L135

import Mathlib
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Definitions.hex_6d.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiSmoothHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

theorem PI.AprimeInfW.expProdU_of_two (hC : CayProdU) (hM : PsiMeasU) (hI : PsiInvU) : ExpProdU := by sorry
