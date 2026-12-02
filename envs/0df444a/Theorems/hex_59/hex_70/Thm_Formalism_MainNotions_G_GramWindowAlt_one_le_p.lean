-- Prove2me | Theorems.hex_59.hex_70.Thm_Formalism_MainNotions_G_GramWindowAlt_one_le_p
-- name    : Formalism.MainNotions.G.GramWindowAlt.one_le_p
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:26:11.378831+00:00
-- url     : https://prove2.me/theorems/5970ceec-6231-5077-a581-920239c13ccb
-- title:
--   Gram Window Alt: one le p
-- statement:
--   The Gram Window Alt construction uses the one le p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NormFockLe.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NormFockLe.lean#L16-L16

import Definitions.hex_2f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LvlDef
import Definitions.hex_f5.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
import Definitions.hex_46.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinPosEqCast
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_a0.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NormFockLe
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
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} {r : ℕ}

theorem Formalism.MainNotions.G.GramWindowAlt.one_le_p : (1 : ℝ) ≤ p := by sorry
