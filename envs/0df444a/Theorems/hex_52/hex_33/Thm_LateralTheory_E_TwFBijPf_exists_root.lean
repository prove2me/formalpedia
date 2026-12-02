-- Prove2me | Theorems.hex_52.hex_33.Thm_LateralTheory_E_TwFBijPf_exists_root
-- name    : LateralTheory.E.TwFBijPf.exists_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:10.607881+00:00
-- url     : https://prove2.me/theorems/52331d1b-338c-5d34-a447-bfb4d2ea6184
-- title:
--   Tw FBij Pf: exists root
-- statement:
--   The Tw FBij Pf construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L70-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L70-L87

import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_3f.hex_ac.Def_Development_EtaleCohomology_EtaleSheaves_TwFBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.TwFBijPf

theorem LateralTheory.E.TwFBijPf.exists_root {A : Type} [CommRing A] {q : ℕ} [NeZero q] (hq : IsUnit (q : A)) (hA : SH A) :
    ∃ ζ : A, aeval ζ (cyclotomic q ℤ) = 0 := by sorry
