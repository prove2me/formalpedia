-- Prove2me | Theorems.hex_63.hex_ca.Thm_Formalism_MainNotions_G_GramWindowAlt_binK_natDegree
-- name    : Formalism.MainNotions.G.GramWindowAlt.binK_natDegree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:18.123067+00:00
-- url     : https://prove2.me/theorems/63ca07f9-5769-5497-8f9c-7189c2580540
-- title:
--   Gram Window Alt: bin K nat Degree
-- statement:
--   The Gram Window Alt construction uses the bin K nat Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L12-L15

import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe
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
open Polynomial Finset Formalism.GM
variable (K : Type) [Field K] [CharZero K]

theorem Formalism.MainNotions.G.GramWindowAlt.binK_natDegree (k : ℕ) : (binK K k).natDegree = k := by sorry
