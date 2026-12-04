-- Prove2me | Theorems.hex_8f.hex_5a.Thm_PI_AprimeInfW_CDX_isUnit_of_mem_cayley_domain
-- name    : PI.AprimeInfW.CDX.isUnit_of_mem_cayley_domain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:59:48.005168+00:00
-- url     : https://prove2.me/theorems/8f5aed62-82c9-56ce-9e4e-4b75faa7f2ae
-- title:
--   CDX: is Unit of mem cayley domain
-- statement:
--   The CDX construction uses the is Unit of mem cayley domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/CayDensEx.lean#L200-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/CayDensEx.lean#L200-L210

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8c.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHaar
import Definitions.hex_99.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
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
open MeasureTheory Topology Metric Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
open PI.AprimeInfW.CDX
variable {n : ℕ} (ε : Fin n → Bool)

theorem PI.AprimeInfW.CDX.isUnit_of_mem_cayley_domain (x : gLie ε) (hx : psiC ε x ∈ HcInf.D0 (pP ε) (pQ ε)) :
    IsUnit (2 - unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))).det := by sorry
