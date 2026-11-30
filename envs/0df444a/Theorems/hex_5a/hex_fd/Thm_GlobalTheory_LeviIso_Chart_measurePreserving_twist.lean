-- Prove2me | Theorems.hex_5a.hex_fd.Thm_GlobalTheory_LeviIso_Chart_measurePreserving_twist
-- name    : GlobalTheory.LeviIso.Chart.measurePreserving_twist
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:35:02.876288+00:00
-- url     : https://prove2.me/theorems/5afd28d2-2600-5e6a-880d-d1e00fbd5434
-- title:
--   Chart: measure Preserving twist
-- statement:
--   The Chart construction uses the measure Preserving twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplementaryBlockUnitaryForms.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ComplementaryBlockUnitaryForms.lean#L77-L83

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_06.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalTriangular
import Definitions.hex_bf.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnBlocksSpanFlagOfBlockTriangularStatement
import Definitions.hex_d5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfIsotropicBlocksStatement
import Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableUnitaryLeviBlockMapStatement
import Definitions.hex_fa.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjGaugeInvariant
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingWithDensity
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNull
import Definitions.hex_e8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIsotropicFlagSelfAdjointLeviIffBlockStatement
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocSizeBlocks
import Definitions.hex_17.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStabilizerMulInvLeviComponentMemUnipotentStatement
import Definitions.hex_4e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviChartMapHaarCarriedInvariantStatement
import Definitions.hex_da.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadialMapUnitaryLeviBlockProductStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi
import Definitions.hex_e9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplementaryBlockUnitaryForms
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
noncomputable section
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.Chart
variable {j : ℕ} {p : Matrix (Fin j) (Fin j) ℂ} {τ : ℂ →+* ℂ}

theorem GlobalTheory.LeviIso.Chart.measurePreserving_twist (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) (hp : p.det ≠ 0) :
    MeasurePreserving (twist p τ) (haarLoc j) (haarLoc j) := by sorry
