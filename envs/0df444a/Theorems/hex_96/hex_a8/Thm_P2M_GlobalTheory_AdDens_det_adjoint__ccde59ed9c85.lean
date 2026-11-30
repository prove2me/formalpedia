-- Prove2me | Theorems.hex_96.hex_a8.Thm_P2M_GlobalTheory_AdDens_det_adjoint__ccde59ed9c85
-- name    : P2M_GlobalTheory_AdDens_det_adjoint__ccde59ed9c85
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:14.252138+00:00
-- url     : https://prove2.me/theorems/96a8d3ca-b9ea-5263-a31a-2f09ce3f3d63
-- title:
--   P2 M Global Theory Ad Dens det adjoint  ccde59ed9c85: P2 M Global Theory Ad Dens det adjoint  ccde59ed9c85
-- statement:
--   The P2 M Global Theory Ad Dens det adjoint  ccde59ed9c85 construction uses the P2 M Global Theory Ad Dens det adjoint  ccde59ed9c85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarDensityConjUnitaryHermitianGroups.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarDensityConjUnitaryHermitianGroups.lean#L16-L21

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_f3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarDensityConjUnitaryHermitianGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.AdDens

theorem P2M_GlobalTheory_AdDens_det_adjoint__ccde59ed9c85 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) : LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by sorry

alias «GlobalTheory».«AdDens».«det_adjoint'» := P2M_GlobalTheory_AdDens_det_adjoint__ccde59ed9c85
