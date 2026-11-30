-- Prove2me | Theorems.hex_b9.hex_83.Thm_Formalism_MainNotions_dGamMink_of
-- name    : Formalism.MainNotions.dGamMink_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:55:02.224934+00:00
-- url     : https://prove2.me/theorems/b983981d-1ce1-5156-aa73-a6320c578409
-- title:
--   Main Notions: d Gam Mink of
-- statement:
--   The Main Notions construction uses the d Gam Mink of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L140-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L140-L164

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.dGamMink_of (D : D7) (C : ℝ) (hC : 0 ≤ C) (hM : MinkLit C) (hc : DGamChoice_at D) :
    GlobalTheoryTheory.DGamMink D (4 * C) := by sorry
