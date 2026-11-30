-- Prove2me | Theorems.hex_4a.hex_e6.Thm_ReciprocityTheory_ReducedBases_T2_filter_ge
-- name    : ReciprocityTheory.ReducedBases.T2.filter_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:10:36.114222+00:00
-- url     : https://prove2.me/theorems/4ae60d26-2e5d-4416-b236-cc8ce7a0f556
-- title:
--   T2: filter ge
-- statement:
--   The T2 construction uses the filter ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReducedBases/LatticeReduction.lean#L130-L135

import Definitions.hex_cc.hex_3c.Def_ReciprocityTheory_ReducedBases_GsInnerBOfLt
import Definitions.hex_77.hex_20.Def_ReciprocityTheory_ReducedBases_ExistsBoundedBasis
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_ReducedBases_LatticeReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ReducedBases ReciprocityTheory.ReducedBases.T2
open Finset InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

theorem ReciprocityTheory.ReducedBases.T2.filter_ge (n : ℕ) (h : n < d) :
    univ.filter (fun j : Fin d => n ≤ j.val) =
      insert ⟨n, h⟩ (univ.filter (fun j : Fin d => n + 1 ≤ j.val)) := by sorry
