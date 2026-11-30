-- Prove2me | Theorems.hex_70.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_inner_indicator_right_regular
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.inner_indicator_right_regular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:34:00.421557+00:00
-- url     : https://prove2.me/theorems/704b8b57-888c-5ccd-8cc2-bb40cdb13a46
-- title:
--   Lap: inner indicator right regular
-- statement:
--   The Lap construction uses the inner indicator right regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ExistsOrthogonalProjectionInner.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ExistsOrthogonalProjectionInner.lean#L70-L76

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_76.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ExistsOrthogonalProjectionInner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.inner_indicator_right_regular (ε : Fin n → Bool) {F : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hF2 : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    {N : Set (Formalism.REAL.UJ ε)} (hN : MeasurableSet N) (hNf : Formalism.REAL.muG ε N ≠ ∞) (y : Formalism.REAL.UJ ε) :
    ⟪(indicatorConstLp 2 hN hNf (1 : ℂ) : L2 ε), rreg ε (Formalism.MainNotions.S.umat y) (toL2 ε F)⟫_ℂ =
      ∫ z in N, F (Formalism.MainNotions.S.umat z * Formalism.MainNotions.S.umat y) ∂(Formalism.REAL.muG ε) := by sorry
