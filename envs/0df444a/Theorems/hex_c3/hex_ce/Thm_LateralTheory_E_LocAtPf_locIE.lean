-- Prove2me | Theorems.hex_c3.hex_ce.Thm_LateralTheory_E_LocAtPf_locIE
-- name    : LateralTheory.E.LocAtPf.locIE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:07.679375+00:00
-- url     : https://prove2.me/theorems/c3ced961-6dbd-5aab-ad72-0ea89e01ee8f
-- title:
--   Loc At Pf: loc IE
-- statement:
--   The Loc At Pf construction uses the loc IE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocAtPf.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocAtPf.lean#L125-L132

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_1f.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LocAtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.LocAtPf
variable {A : Type} [CommRing A] (S : Submonoid A)
variable (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B]

theorem LateralTheory.E.LocAtPf.locIE (S : Submonoid A) (B : Type) [CommRing B] [Algebra A B] [IsLocalization S B] :
    IE (CommRingCat.ofHom (algebraMap A B)) := by sorry
