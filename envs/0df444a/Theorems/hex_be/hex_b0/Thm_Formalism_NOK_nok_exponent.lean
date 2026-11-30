-- Prove2me | Theorems.hex_be.hex_b0.Thm_Formalism_NOK_nok_exponent
-- name    : Formalism.NOK.nok_exponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:39:42.281951+00:00
-- url     : https://prove2.me/theorems/beb0ec4c-eef5-4492-8307-d8c646b7629f
-- title:
--   NOK: nok exponent
-- statement:
--   The NOK construction uses the nok exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L40-L50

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

theorem Formalism.NOK.nok_exponent (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (g h j ell : ℕ) (hj : 1 ≤ j) (r κ R K : ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ R) (hκ : κ ≤ K) :
    let σ : ℝ := sigNOK ℓ (3 * g) ((h + 2 * g) / (ℓ - 1) + 1) j
    2 * r + 4 * σ + max r (2 * (2 * σ + r + 2 * g * ell)) + 2 * κ ≤
      4 * R + 8 * (3 / 2 * ((h : ℝ) + 2 * g) / ((ℓ : ℝ) - 1) ^ (j + 1) + 9 / 4 * g + 7 / 4) +
        4 * g * ell + 2 * K := by sorry
