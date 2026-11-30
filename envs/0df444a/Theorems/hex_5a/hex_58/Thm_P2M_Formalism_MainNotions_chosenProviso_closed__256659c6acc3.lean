-- Prove2me | Theorems.hex_5a.hex_58.Thm_P2M_Formalism_MainNotions_chosenProviso_closed__256659c6acc3
-- name    : P2M_Formalism_MainNotions_chosenProviso_closed__256659c6acc3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:33.466309+00:00
-- url     : https://prove2.me/theorems/5a583222-b9a7-5fd9-917f-a9c025f6254c
-- title:
--   P2 M Formalism Main Notions chosen Proviso closed  256659c6acc3: P2 M Formalism Main Notions chosen Proviso closed  256659c6acc3
-- statement:
--   The P2 M Formalism Main Notions chosen Proviso closed  256659c6acc3 construction uses the P2 M Formalism Main Notions chosen Proviso closed  256659c6acc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L290-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L290-L292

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

theorem P2M_Formalism_MainNotions_chosenProviso_closed__256659c6acc3 (𝒞 : FamClass) (C3 C0 : ℝ) (hC0 : Real.exp 1 ≤ C0) :
    Closed 𝒞 (fun Fm _ => StandardLattice.FamilyPartFour Fm C3 → RankTiesF Fm → ChosenProviso Fm C0) := by sorry

alias «Formalism».«MainNotions».«chosenProviso_closed'» := P2M_Formalism_MainNotions_chosenProviso_closed__256659c6acc3
