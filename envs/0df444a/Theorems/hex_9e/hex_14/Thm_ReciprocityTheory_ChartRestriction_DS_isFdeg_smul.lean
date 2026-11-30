-- Prove2me | Theorems.hex_9e.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_isFdeg_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.isFdeg_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:53:39.180426+00:00
-- url     : https://prove2.me/theorems/9e146669-85c7-5557-b7c1-62307bee4aef
-- title:
--   DS: is Fdeg smul
-- statement:
--   The DS construction uses the is Fdeg smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdegTransfer.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdegTransfer.lean#L14-L23

import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.isFdeg_smul {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {μ : Measure (Formalism.REAL.UJ ε)} {d c : ℝ} (hc : 0 < c)
    (hd : Formalism.MainNotions.S.IsFdeg μ σ d) : Formalism.MainNotions.S.IsFdeg (ENNReal.ofReal c • μ) σ (d / c) := by sorry
