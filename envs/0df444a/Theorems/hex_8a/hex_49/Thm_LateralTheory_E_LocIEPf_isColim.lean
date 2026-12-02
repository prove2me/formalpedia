-- Prove2me | Theorems.hex_8a.hex_49.Thm_LateralTheory_E_LocIEPf_isColim
-- name    : LateralTheory.E.LocIEPf.isColim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:49.254819+00:00
-- url     : https://prove2.me/theorems/8a496909-3f39-5dbb-983c-27ddc06c5c4b
-- title:
--   Loc IEPf: is Colim
-- statement:
--   The Loc IEPf construction uses the is Colim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocIEPf.lean#L81-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocIEPf.lean#L81-L119

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Definitions.hex_71.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LocIEPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LocIEPf
variable {A : Type} [CommRing A]
variable (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]

theorem LateralTheory.E.LocIEPf.isColim : Nonempty (IsColimit (Cocone.mk _ (sN S B))) := by sorry
