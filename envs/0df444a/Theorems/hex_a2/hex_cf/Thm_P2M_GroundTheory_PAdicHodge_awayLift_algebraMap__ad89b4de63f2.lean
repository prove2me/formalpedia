-- Prove2me | Theorems.hex_a2.hex_cf.Thm_P2M_GroundTheory_PAdicHodge_awayLift_algebraMap__ad89b4de63f2
-- name    : P2M_GroundTheory_PAdicHodge_awayLift_algebraMap__ad89b4de63f2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:12:36.695265+00:00
-- url     : https://prove2.me/theorems/a2cf570c-c039-5e04-a266-832fc77008e7
-- title:
--   P2 M Ground Theory PAdic Hodge away Lift algebra Map  ad89b4de63f2: P2 M Ground Theory PAdic Hodge away Lift algebra Map  ad89b4de63f2
-- statement:
--   The P2 M Ground Theory PAdic Hodge away Lift algebra Map  ad89b4de63f2 construction uses the P2 M Ground Theory PAdic Hodge away Lift algebra Map  ad89b4de63f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegular.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegular.lean#L13-L15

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

theorem P2M_GroundTheory_PAdicHodge_awayLift_algebraMap__ad89b4de63f2 (x : R) :
    Localization.awayLift f t ht (algebraMap R (Localization.Away t) x) = f x := by sorry

alias «GroundTheory».«PAdicHodge».«awayLift_algebraMap'» := P2M_GroundTheory_PAdicHodge_awayLift_algebraMap__ad89b4de63f2
