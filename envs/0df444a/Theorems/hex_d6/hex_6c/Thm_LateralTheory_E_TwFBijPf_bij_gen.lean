-- Prove2me | Theorems.hex_d6.hex_6c.Thm_LateralTheory_E_TwFBijPf_bij_gen
-- name    : LateralTheory.E.TwFBijPf.bij_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:26.231345+00:00
-- url     : https://prove2.me/theorems/d66c4ffe-871b-5722-8f1b-cc7173b25b4e
-- title:
--   Tw FBij Pf: bij gen
-- statement:
--   The Tw FBij Pf construction uses the bij gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L174-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L174-L176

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

theorem LateralTheory.E.TwFBijPf.bij_gen {q : ℕ} [NeZero q] (i : ℤ) {X Y : CommRingCat.{0}} [IsLocalRing X] [IsLocalRing Y] (g : X ⟶ Y)
    (ζ : Prim q X) : Function.Bijective ((twF q i).map g).hom := by sorry
