-- Prove2me | Theorems.hex_ac.hex_7a.Thm_LateralTheory_E_FPColimPf_cocone_app
-- name    : LateralTheory.E.FPColimPf.cocone_app
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:28.090971+00:00
-- url     : https://prove2.me/theorems/ac7af09a-479e-50fd-b588-fa85f4a364e7
-- title:
--   FPColim Pf: cocone app
-- statement:
--   The FPColim Pf construction uses the cocone app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L158-L159

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
variable (X : CommRingCat.{0}) (A : Type) [CommRing A] [Algebra X A]
variable {X}

theorem LateralTheory.E.FPColimPf.cocone_app (i : Idx X A) (x : D i) :
    ((Under.forget X ⋙ forget CommRingCat).mapCocone (cocone A)).ι.app i x = toA i x := by sorry
