-- Prove2me | Theorems.hex_57.hex_a4.Thm_Formalism_NOK_nok_rel_base
-- name    : Formalism.NOK.nok_rel_base
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:51:12.911806+00:00
-- url     : https://prove2.me/theorems/57a4f842-2868-5c0f-8802-516d5a717173
-- title:
--   NOK: nok rel base
-- statement:
--   The NOK construction uses the nok rel base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L30-L38

import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Definitions.hex_39.hex_ff.Def_Formalism_GaussValuationBounds_GaussValueContraction_SigBound
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis
import Definitions.hex_06.hex_79.Def_Formalism_GaussValuationBounds_GaussValueContraction_KapBoundProof
import Definitions.hex_b4.hex_ad.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussMul
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK

theorem Formalism.NOK.nok_rel_base {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (B : Formalism.WachCohomologyFacts.Base O A) (hℓ : 3 ≤ B.ℓ) (E M j r : ℕ) (hj : 1 ≤ j) :
    (B.ℓ : A) ^ sigNOK B.ℓ E M j * ((⇑B.φ)^[j] B.X) ^ r ∈
      Ideal.span {(B.ℓ : A) ^ (r + padicValNat B.ℓ r.factorial),
        B.X ^ M * ∏ s ∈ Finset.range j, B.p s ^ E} := by sorry
