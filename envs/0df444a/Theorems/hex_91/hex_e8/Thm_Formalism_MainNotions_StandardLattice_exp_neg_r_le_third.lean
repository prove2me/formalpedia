-- Prove2me | Theorems.hex_91.hex_e8.Thm_Formalism_MainNotions_StandardLattice_exp_neg_r_le_third
-- name    : Formalism.MainNotions.StandardLattice.exp_neg_r_le_third
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:47:43.984129+00:00
-- url     : https://prove2.me/theorems/91e88031-b69c-5eb9-99b5-8dda6f539df6
-- title:
--   Standard Lattice: exp neg r le third
-- statement:
--   The Standard Lattice construction uses the exp neg r le third property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogFactorialProductDifference.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LogFactorialProductDifference.lean#L7-L20

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_21.hex_fc.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogFactorialProductDifference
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

theorem Formalism.MainNotions.StandardLattice.exp_neg_r_le_third (D : D7) : Real.exp (-(D.R.r : ℝ)) ≤ 1 / 3 := by sorry
