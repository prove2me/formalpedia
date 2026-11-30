-- Prove2me | Theorems.hex_c5.hex_3a.Thm_Formalism_MainNotions_StandardLattice_abs_log_sub_le_div
-- name    : Formalism.MainNotions.StandardLattice.abs_log_sub_le_div
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:15:38.399136+00:00
-- url     : https://prove2.me/theorems/c53acd52-4995-5fda-b5df-3f059df8ac37
-- title:
--   Standard Lattice: abs log sub le div
-- statement:
--   The Standard Lattice construction uses the abs log sub le div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogVandermondeVariationGeneric.lean#L7-L29

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

theorem Formalism.MainNotions.StandardLattice.abs_log_sub_le_div (X X' e c : ℝ) (hc : 0 < c) (hX : c ≤ X) (hX' : c ≤ X') (he : |X - X'| ≤ e) :
    |Real.log X - Real.log X'| ≤ e / c := by sorry
