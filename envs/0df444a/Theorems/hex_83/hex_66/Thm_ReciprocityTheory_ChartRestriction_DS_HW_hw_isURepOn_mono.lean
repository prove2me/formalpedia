-- Prove2me | Theorems.hex_83.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hw_isURepOn_mono
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.hw_isURepOn_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:40:00.152362+00:00
-- url     : https://prove2.me/theorems/836651e7-ec6a-5dbc-9a7e-c1594426ff8d
-- title:
--   HW: hw is URep On mono
-- statement:
--   The HW construction uses the hw is URep On mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/WeylBridge.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/WeylBridge.lean#L23-L27

import Definitions.hex_63.hex_57.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_WeylForK
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW

theorem ReciprocityTheory.ChartRestriction.DS.HW.hw_isURepOn_mono {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G G' : Set (Matrix (Fin n) (Fin n) ℂ)} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (h : G' ⊆ G)
    (hU : Formalism.MainNotions.S.IsURepOn G σ) : Formalism.MainNotions.S.IsURepOn G' σ := by sorry
