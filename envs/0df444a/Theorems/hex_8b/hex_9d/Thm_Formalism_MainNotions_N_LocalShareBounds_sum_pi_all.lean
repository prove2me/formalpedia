-- Prove2me | Theorems.hex_8b.hex_9d.Thm_Formalism_MainNotions_N_LocalShareBounds_sum_pi_all
-- name    : Formalism.MainNotions.N.LocalShareBounds.sum_pi_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:32:09.720187+00:00
-- url     : https://prove2.me/theorems/8b9d7ec3-5542-50f7-ab51-ccb053aae2d1
-- title:
--   Local Share Bounds: sum pi all
-- statement:
--   The Local Share Bounds construction uses the sum pi all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StmtLocFOfCountsAll.lean#L41-L57

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology

theorem Formalism.MainNotions.N.LocalShareBounds.sum_pi_all {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (S0 : Finset α)
    (w : ι → α → ℝ) (Q : α → Prop) [DecidablePred Q] :
    ∑ t ∈ Fintype.piFinset (fun _ : ι => S0), (if ∀ i, Q (t i) then ∏ i, w i (t i) else 0) =
      ∏ i, ∑ a ∈ S0.filter Q, w i a := by sorry
