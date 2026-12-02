-- Prove2me | Theorems.hex_5e.hex_48.Thm_LateralTheory_E_IdemCoverPf_E_mul_alg
-- name    : LateralTheory.E.IdemCoverPf.E_mul_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:08.67798+00:00
-- url     : https://prove2.me/theorems/5e48bb8c-93a4-5f0d-b615-b06c8455fe47
-- title:
--   Idem Cover Pf: E mul alg
-- statement:
--   The Idem Cover Pf construction uses the E mul alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean#L30-L35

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

theorem LateralTheory.E.IdemCoverPf.E_mul_alg (c : C) : Ei c * algebraMap C (D C) c = 0 := by sorry
