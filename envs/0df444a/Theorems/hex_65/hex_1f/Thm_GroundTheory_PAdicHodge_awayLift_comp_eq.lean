-- Prove2me | Theorems.hex_65.hex_1f.Thm_GroundTheory_PAdicHodge_awayLift_comp_eq
-- name    : GroundTheory.PAdicHodge.awayLift_comp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:12:58.62558+00:00
-- url     : https://prove2.me/theorems/651f5d30-a737-59ac-9989-3cdb25e55ae9
-- title:
--   PAdic Hodge: away Lift comp eq
-- statement:
--   The PAdic Hodge construction uses the away Lift comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegular.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegular.lean#L29-L38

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

theorem GroundTheory.PAdicHodge.awayLift_comp_eq (g : Localization.Away t →+* Localization.Away t) (h : F →+* F)
    (hgh : ∀ x : R, Localization.awayLift f t ht (g (algebraMap R (Localization.Away t) x)) =
      h (f x)) (z : Localization.Away t) :
    Localization.awayLift f t ht (g z) = h (Localization.awayLift f t ht z) := by sorry
