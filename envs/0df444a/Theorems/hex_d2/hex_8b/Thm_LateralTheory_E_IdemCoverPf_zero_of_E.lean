-- Prove2me | Theorems.hex_d2.hex_8b.Thm_LateralTheory_E_IdemCoverPf_zero_of_E
-- name    : LateralTheory.E.IdemCoverPf.zero_of_E
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:10.62395+00:00
-- url     : https://prove2.me/theorems/d28b1c2f-e5f7-5c90-bc6d-7f9e06c0d59e
-- title:
--   Idem Cover Pf: zero of E
-- statement:
--   The Idem Cover Pf construction uses the zero of E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L117-L120

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
variable (r : Ideal (D C)) [r.IsPrime]
local notation "L" => Localization.AtPrime r

theorem LateralTheory.E.IdemCoverPf.zero_of_E (a : C) (h : Ei a ∉ r) : algebraMap (D C) L (algebraMap C (D C) a) = 0 := by sorry
