-- Prove2me | Theorems.hex_8f.hex_58.Thm_P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_blk_surj__5001303031fa
-- name    : P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_blk_surj__5001303031fa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:35.445234+00:00
-- url     : https://prove2.me/theorems/8f58b4b4-0944-5c31-9d1a-0a42fd6c34aa
-- title:
--   P2 M Reciprocity Theory Chart Restriction TR Weyl sp blk surj  5001303031fa: P2 M Reciprocity Theory Chart Restriction TR Weyl sp blk surj  5001303031fa
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction TR Weyl sp blk surj  5001303031fa construction uses the P2 M Reciprocity Theory Chart Restriction TR Weyl sp blk surj  5001303031fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SpBlkSurj.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/SpBlkSurj.lean#L17-L19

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

theorem P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_blk_surj__5001303031fa (ε : Fin n → Bool) (c : Bool) (a : Fin n) (h : ε a = c) : ∃ r, blk ε c r = a := by sorry

alias «ReciprocityTheory».«ChartRestriction».«TR».«Weyl».«sp_blk_surj'» := P2M_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_blk_surj__5001303031fa
