-- Prove2me | Theorems.hex_99.hex_4a.Thm_GroundTheory_PAdicHodge_ACris_exists_mul_pow_eq_of_away
-- name    : GroundTheory.PAdicHodge.ACris.exists_mul_pow_eq_of_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:47:00.57429+00:00
-- url     : https://prove2.me/theorems/994a70a2-fde2-5bbe-ac96-83196db9fec2
-- title:
--   ACris: exists mul pow eq of away
-- statement:
--   The ACris construction uses the exists mul pow eq of away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L18-L24

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.ACris.exists_mul_pow_eq_of_away {R B : Type*} [CommRing R] [CommRing B] {r : R} (g : R →+* B)
    (f : Localization.Away r →+* B) (hfg : ∀ a, f (algebraMap R _ a) = g a)
    (x : Localization.Away r) : ∃ (w : R) (n : ℕ), f x * g r ^ n = g w := by sorry
