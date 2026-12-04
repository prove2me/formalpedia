-- Prove2me | Theorems.hex_ae.hex_b6.Thm_GroundTheory_PAdicHodge_awayLift_injective
-- name    : GroundTheory.PAdicHodge.awayLift_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:12:48.953317+00:00
-- url     : https://prove2.me/theorems/aeb6e277-d5a6-5f79-943b-72d54d64ea37
-- title:
--   PAdic Hodge: away Lift injective
-- statement:
--   The PAdic Hodge construction uses the away Lift injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegular.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegular.lean#L17-L27

import Mathlib
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {R F : Type*} [CommRing R] [CommRing F] {t : R} (f : R →+* F) (ht : IsUnit (f t))

theorem GroundTheory.PAdicHodge.awayLift_injective (hf : Function.Injective f) :
    Function.Injective (Localization.awayLift f t ht) := by sorry
