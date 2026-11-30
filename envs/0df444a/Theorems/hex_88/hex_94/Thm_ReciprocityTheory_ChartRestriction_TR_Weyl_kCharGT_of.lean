-- Prove2me | Theorems.hex_88.hex_94.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_kCharGT_of
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.kCharGT_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:12:42.21294+00:00
-- url     : https://prove2.me/theorems/88947985-7b58-56a4-99ef-1e8bfb0819cb
-- title:
--   Weyl: k Char GT of
-- statement:
--   The Weyl construction uses the k Char GT of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SpBlkSurj.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SpBlkSurj.lean#L83-L96

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_a6.hex_d2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7
open Matrix TensorProduct ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.kCharGT_of (hU : UCharStatement) : KCharGTStatement := by sorry
