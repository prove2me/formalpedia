-- Prove2me | Theorems.hex_8b.hex_a5.Thm_PI_ProdFormulaE_HaarBox_continuous_coord
-- name    : PI.ProdFormulaE.HaarBox.continuous_coord
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:38:07.484984+00:00
-- url     : https://prove2.me/theorems/8ba59a84-b326-4d60-ad2b-bbeed47b53f3
-- title:
--   Haar Box: continuous coord
-- statement:
--   The Haar Box construction uses the continuous coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/HaarBox.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/HaarBox.lean#L53-L55

import Mathlib
import Definitions.hex_55.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_HaarBox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Measure ValuativeRel Topology Filter Module
open scoped NNReal ENNReal Pointwise
open PI PI.ProdFormulaE PI.ProdFormulaE.HaarBox
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {E : Type} [AddCommGroup E] [Module K E] [TopologicalSpace E] [IsModuleTopology K E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PI.ProdFormulaE.HaarBox.continuous_coord (b : Basis ι K E) (i : ι) : Continuous fun x : E => b.repr x i := by sorry
