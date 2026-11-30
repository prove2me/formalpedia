-- Prove2me | Theorems.hex_55.hex_6b.Thm_Formalism_MainNotions_chosenProviso_sup
-- name    : Formalism.MainNotions.chosenProviso_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:18:56.459479+00:00
-- url     : https://prove2.me/theorems/556b7144-d3fd-5efa-a9aa-1d4ef43a506f
-- title:
--   Main Notions: chosen Proviso sup
-- statement:
--   The Main Notions construction uses the chosen Proviso sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L249-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L249-L269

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

theorem Formalism.MainNotions.chosenProviso_sup {eps : ℝ} (Fm : FamP eps) (C3 C0 : ℝ) (hC0 : Real.exp 1 ≤ C0) (h4 : StandardLattice.FamilyPartFour Fm C3)
    (hR : LinkB.RankHypF Fm) : ChosenProviso Fm C0 := by sorry
