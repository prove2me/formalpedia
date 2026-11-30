-- Prove2me | Theorems.hex_58.hex_ff.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_sub_smul
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.sp_sub_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:28:27.810069+00:00
-- url     : https://prove2.me/theorems/58ff9a31-cbe1-52af-ab8e-170c2e512f24
-- title:
--   Weyl: sp sub smul
-- statement:
--   The Weyl construction uses the sp sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitA.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SplitA.lean#L87-L90

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_21.hex_c1.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.sp_sub_smul (ε : Fin n → Bool) (c : Bool) (x : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    sp_sub ε c (x • M) = x • sp_sub ε c M := by sorry
