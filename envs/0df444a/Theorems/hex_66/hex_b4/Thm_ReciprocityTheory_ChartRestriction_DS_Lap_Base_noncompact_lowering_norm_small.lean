-- Prove2me | Theorems.hex_66.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_noncompact_lowering_norm_small
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.noncompact_lowering_norm_small
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:11.392447+00:00
-- url     : https://prove2.me/theorems/66b45f61-4d03-574a-a030-d2a9ad439b6a
-- title:
--   Base: noncompact lowering norm small
-- statement:
--   The Base construction uses the noncompact lowering norm small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NoncompactLoweringNormSmall.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NoncompactLoweringNormSmall.lean#L35-L49

import Definitions.hex_5e.hex_90.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_DoubleSumDiagSplit
import Definitions.hex_65.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NoncompactLoweringNormSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {E : Fin n → Fin n → Module.End ℂ M} {lam : Fin n → ℝ} {w : M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.noncompact_lowering_norm_small (hw : IsHWDatum ε E lam w) {a b : Fin n} (hab : a < b) (hne : ε a ≠ ε b) :
    ‖E b a w‖ ^ 2 ≤ |nsq (rho n) - nsq (rhoN ε - rhoC ε)| := by sorry
