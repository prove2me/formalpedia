-- Prove2me | Theorems.hex_54.hex_e0.Thm_Formalism_MainNotions_G_GramWindowAlt_restWin_of_lvl
-- name    : Formalism.MainNotions.G.GramWindowAlt.restWin_of_lvl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:05:30.077912+00:00
-- url     : https://prove2.me/theorems/54e087af-9e12-5e96-8df9-a8ee42d6cc5a
-- title:
--   Gram Window Alt: rest Win of lvl
-- statement:
--   The Gram Window Alt construction uses the rest Win of lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/RestWinOfLvl.lean#L24-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/RestWinOfLvl.lean#L24-L63

import Definitions.hex_2f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LvlDef
import Definitions.hex_ee.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfMinimalVector
import Definitions.hex_26.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FockKSmulRight
import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}

theorem Formalism.MainNotions.G.GramWindowAlt.restWin_of_lvl {CYb Cde Ck CD Cb Cc : ℝ} (hCYb : 1 ≤ CYb) (hCE1 : 0 ≤ CE1) (hCE2 : 0 ≤ CE2)
    (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X) (CM : ℝ) (hL : WinLvl) (hN : RestWinNum C0 CE1 CE2 X CM)
    (haw : X.L.a ∈ X.winA) :
    RestWin C0 CE1 CE2 X CM := by sorry
