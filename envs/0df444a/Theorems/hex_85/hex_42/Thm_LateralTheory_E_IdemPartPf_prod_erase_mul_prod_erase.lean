-- Prove2me | Theorems.hex_85.hex_42.Thm_LateralTheory_E_IdemPartPf_prod_erase_mul_prod_erase
-- name    : LateralTheory.E.IdemPartPf.prod_erase_mul_prod_erase
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:57:00.810188+00:00
-- url     : https://prove2.me/theorems/8542a1ae-9f48-53e3-8db9-8e92e4e6c4d9
-- title:
--   Idem Part Pf: prod erase mul prod erase
-- statement:
--   The Idem Part Pf construction uses the prod erase mul prod erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemPartPf.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemPartPf.lean#L7-L12

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
import Definitions.hex_13.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_IdemPartPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.IdemPartPf
open Finset

theorem LateralTheory.E.IdemPartPf.prod_erase_mul_prod_erase {A : Type} [CommRing A] {n : ℕ} (y : Fin n → A)
    (h0 : ∏ l, y l = 0) {l m : Fin n} (hlm : l ≠ m) :
    (∏ k ∈ univ.erase l, y k) * (∏ k ∈ univ.erase m, y k) = 0 := by sorry
