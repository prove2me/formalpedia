-- Prove2me | Theorems.hex_50.hex_8d.Thm_PI_AprimeInfW_lie_zero_of_cols
-- name    : PI.AprimeInfW.lie_zero_of_cols
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:49:09.539239+00:00
-- url     : https://prove2.me/theorems/508d1db9-f058-5e9a-9c8b-3550ee21ff54
-- title:
--   Aprime Inf W: lie zero of cols
-- statement:
--   The Aprime Inf W construction uses the lie zero of cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpInj.lean#L86-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpInj.lean#L86-L104

import Mathlib
import Definitions.hex_2d.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpParts
import Definitions.hex_d2.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqOneOfToHAFin
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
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
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix NNReal

theorem PI.AprimeInfW.lie_zero_of_cols {n : ℕ} (ε : Fin n → Bool) (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ)
    (hL : Mᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * M = 0) (hB : ∀ i ∈ S, ∀ j ∈ S, M i j = 0)
    (hC : M * Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) = 0) : M = 0 := by sorry
