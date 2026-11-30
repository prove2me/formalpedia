-- Prove2me | Theorems.hex_87.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcThVd_ne
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcThVd_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:40:57.758716+00:00
-- url     : https://prove2.me/theorems/87364d07-5bcb-577d-9ec8-302cf93098bb
-- title:
--   Lem K: vc Th Vd ne
-- statement:
--   The Lem K construction uses the vc Th Vd ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaCone.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaCone.lean#L42-L51

import Definitions.hex_53.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeC
import Definitions.hex_db.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcThVd_ne (lam : Fin n → ℝ) (hanti : StrictAnti lam) (s : Fin n) :
    ∀ k < n, k ≠ vcRVd n s → vcThVd lam k ≠ vcThVd lam (vcRVd n s) := by sorry
