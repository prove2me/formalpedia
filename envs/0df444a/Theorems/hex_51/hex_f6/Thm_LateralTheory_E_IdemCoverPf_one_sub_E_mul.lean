-- Prove2me | Theorems.hex_51.hex_f6.Thm_LateralTheory_E_IdemCoverPf_one_sub_E_mul
-- name    : LateralTheory.E.IdemCoverPf.one_sub_E_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:08.651441+00:00
-- url     : https://prove2.me/theorems/51f64510-b907-50c1-92e7-b1a7ba6ac2eb
-- title:
--   Idem Cover Pf: one sub E mul
-- statement:
--   The Idem Cover Pf construction uses the one sub E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L37-L42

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

theorem LateralTheory.E.IdemCoverPf.one_sub_E_mul (a b : C) : 1 - Ei (a * b) = (1 - Ei a) * (1 - Ei b) := by sorry
