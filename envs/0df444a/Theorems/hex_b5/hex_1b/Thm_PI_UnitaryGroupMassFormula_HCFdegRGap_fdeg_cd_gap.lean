-- Prove2me | Theorems.hex_b5.hex_1b.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_fdeg_cd_gap
-- name    : PI.UnitaryGroupMassFormula.HCFdegRGap.fdeg_cd_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:12.454075+00:00
-- url     : https://prove2.me/theorems/b51bff76-ada3-5177-a21b-19aec385dbb5
-- title:
--   HCFdeg RGap: fdeg cd gap
-- statement:
--   The HCFdeg RGap construction uses the fdeg cd gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalDegreeGap/HCFdegRGapHolds.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalDegreeGap/HCFdegRGapHolds.lean#L83-L106

import Definitions.hex_6e.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGap
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HCFdegRGap
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S

theorem PI.UnitaryGroupMassFormula.HCFdegRGap.fdeg_cd_gap {n : ℕ} {ε : Fin n → Bool} (hp : 1 ≤ ReciprocityTheory.ChartRestriction.DS.pOf ε)
    (hq : 1 ≤ ReciprocityTheory.ChartRestriction.DS.qOf ε) {lam : Fin n → ℝ} (hlam : Formalism.QuantumDeterminants.IsHCParam lam) {h : ℝ}
    (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hh : ReciprocityTheory.ChartRestriction.DS.thrStar ε + 1 < h)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) {v : H} (hv : v ≠ 0) :
    fdegOf (ReciprocityTheory.ChartRestriction.DS.muCD ε) σ v = ReciprocityTheory.ChartRestriction.DS.dimVlam lam := by sorry
