-- Prove2me | Theorems.hex_4a.hex_a7.Thm_Formalism_MainNotions_G_GramWindowAlt_q_num
-- name    : Formalism.MainNotions.G.GramWindowAlt.q_num
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:10:43.480751+00:00
-- url     : https://prove2.me/theorems/4aa7e549-17e9-5637-97a4-d105817b63f5
-- title:
--   Gram Window Alt: q num
-- statement:
--   The Gram Window Alt construction uses the q num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L126-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L126-L151

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.GramWindowAlt.q_num (J W a k Y b' p : ℝ) (hY : 1 ≤ Y) (hk : 5 ≤ k) (hb : 0 < b') (hpk : k ^ 2 * Y ^ 2 ≤ p) (hpb : p * b' < a)
    (hJ : J ≤ 5 / 2 * b') (hW : a / (k * Y) ≤ W) : 0 < W ∧ J / W ≤ 1 / (2 * Y) := by sorry
