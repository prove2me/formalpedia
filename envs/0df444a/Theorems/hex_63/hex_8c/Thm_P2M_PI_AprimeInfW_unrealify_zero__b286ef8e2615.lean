-- Prove2me | Theorems.hex_63.hex_8c.Thm_P2M_PI_AprimeInfW_unrealify_zero__b286ef8e2615
-- name    : P2M_PI_AprimeInfW_unrealify_zero__b286ef8e2615
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:32:50.725964+00:00
-- url     : https://prove2.me/theorems/638c056f-fc6f-4115-8240-38b2c3c5c0b5
-- title:
--   P2 M PI Aprime Inf W unrealify zero  b286ef8e2615: P2 M PI Aprime Inf W unrealify zero  b286ef8e2615
-- statement:
--   The P2 M PI Aprime Inf W unrealify zero  b286ef8e2615 construction uses the P2 M PI Aprime Inf W unrealify zero  b286ef8e2615 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExpCut.lean#L136-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExpCut.lean#L136-L138

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpProdSt
import Definitions.hex_57.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ChartChg
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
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
open scoped Classical

theorem P2M_PI_AprimeInfW_unrealify_zero__b286ef8e2615 (n : ℕ) : unrealify (0 : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = 0 := by sorry

alias «PI».«AprimeInfW».«unrealify_zero'» := P2M_PI_AprimeInfW_unrealify_zero__b286ef8e2615
