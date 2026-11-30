-- Prove2me | Theorems.hex_b9.hex_4b.Thm_Formalism_NOK_pow_mem_span_pair_pow
-- name    : Formalism.NOK.pow_mem_span_pair_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:14:58.47148+00:00
-- url     : https://prove2.me/theorems/b94b8dd0-773a-4536-af8e-bc19c12da1e6
-- title:
--   NOK: pow mem span pair pow
-- statement:
--   The NOK construction uses the pow mem span pair pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/GaussValueContractionProofFactVariant.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/GaussValueContractionProofFactVariant.lean#L9-L32

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK

theorem Formalism.NOK.pow_mem_span_pair_pow {R : Type} [CommRing R] (a b p : R) (z c m : ℕ)
    (hp : p ∈ Ideal.span {a, b}) (h : c + m ≤ z + 1) :
    p ^ z ∈ Ideal.span {a ^ c, b ^ m} := by sorry
