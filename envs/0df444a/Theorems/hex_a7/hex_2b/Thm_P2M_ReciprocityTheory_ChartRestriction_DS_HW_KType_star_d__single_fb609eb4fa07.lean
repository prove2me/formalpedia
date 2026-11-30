-- Prove2me | Theorems.hex_a7.hex_2b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_star_d__single_fb609eb4fa07
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_star_d__single_fb609eb4fa07
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:55:52.562505+00:00
-- url     : https://prove2.me/theorems/a72b22f3-7b45-5688-925a-69f0736a0f44
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS HW KType star d  single fb609eb4fa07: P2 M Reciprocity Theory Chart Restriction DS HW KType star d  single fb609eb4fa07
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS HW KType star d  single fb609eb4fa07 construction uses the P2 M Reciprocity Theory Chart Restriction DS HW KType star d  single fb609eb4fa07 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/HasDerivAtRealOfComplex.lean#L247-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/HasDerivAtRealOfComplex.lean#L247-L252

import Definitions.hex_19.hex_13.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OpEqExp
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_star_d__single_fb609eb4fa07 {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ)
    {a b : Fin n} (hab : ε a = ε b) :
    star (T.dτ (Matrix.single a b 1)) = T.dτ (Matrix.single b a 1) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«HW».«KType».«star_dτ_single» := P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_star_d__single_fb609eb4fa07
