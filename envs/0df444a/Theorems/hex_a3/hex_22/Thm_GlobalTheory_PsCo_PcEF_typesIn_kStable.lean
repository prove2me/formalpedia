-- Prove2me | Theorems.hex_a3.hex_22.Thm_GlobalTheory_PsCo_PcEF_typesIn_kStable
-- name    : GlobalTheory.PsCo.PcEF.typesIn_kStable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:53.882484+00:00
-- url     : https://prove2.me/theorems/a3228ebd-36ae-5777-94b5-6ee9ebf1dd6d
-- title:
--   Pc EF: types In k Stable
-- statement:
--   The Pc EF construction uses the types In k Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages.lean#L24-L35

import Mathlib
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDimStableIsSumOfKTypes
import Definitions.hex_a4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyAveragesFiniteWeightStableSubspace
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleSubTop
import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.typesIn_kStable (ε : Fin n → Bool) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : GlobalTheory.PsCo.Pc1.Mat n → (H →L[ℂ] H)) (A : Set (Fin n → ℝ)) : Formalism.MainNotions.S.IsKStableOn ε σ (typesIn ε σ A) := by sorry
