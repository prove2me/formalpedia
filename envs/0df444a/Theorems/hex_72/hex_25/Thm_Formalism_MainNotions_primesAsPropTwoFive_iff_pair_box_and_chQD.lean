-- Prove2me | Theorems.hex_72.hex_25.Thm_Formalism_MainNotions_primesAsPropTwoFive_iff_pair_box_and_chQD
-- name    : Formalism.MainNotions.primesAsPropTwoFive_iff_pair_box_and_chQD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:19:17.501003+00:00
-- url     : https://prove2.me/theorems/72259e6e-3b93-56d4-b389-16dfc79e1b27
-- title:
--   Main Notions: primes As Prop Two Five iff pair box and ch QD
-- statement:
--   The Main Notions construction uses the primes As Prop Two Five iff pair box and ch QD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MainSup.lean#L65-L68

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

theorem Formalism.MainNotions.primesAsPropTwoFive_iff_pair_box_and_chQD (D : D7) (x eps C : ℝ) :
    ShortIntervalPrimes.PrimesAsPropTwoFive D x eps C ↔ (∃ Y : ℝ, 1 < Y ∧ Y ≤ x ∧ ShortIntervalPrimes.PairAt Y eps D.host.q D.host.d) ∧ ShortIntervalPrimes.PropTwoSixBoxHypothesis D x eps ∧
      ChQD_at D x eps C := by sorry
