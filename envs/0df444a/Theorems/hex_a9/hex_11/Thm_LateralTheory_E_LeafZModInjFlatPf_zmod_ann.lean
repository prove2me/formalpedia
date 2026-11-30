-- Prove2me | Theorems.hex_a9.hex_11.Thm_LateralTheory_E_LeafZModInjFlatPf_zmod_ann
-- name    : LateralTheory.E.LeafZModInjFlatPf.zmod_ann
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:15.128211+00:00
-- url     : https://prove2.me/theorems/a91115a2-43ec-515d-9849-0db6e1daa22c
-- title:
--   Leaf ZMod Inj Flat Pf: zmod ann
-- statement:
--   The Leaf ZMod Inj Flat Pf construction uses the zmod ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafZModInjFlatPf.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafZModInjFlatPf.lean#L60-L82

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_72.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafZModInjFlatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafZModInjFlatPf
universe v

theorem LateralTheory.E.LeafZModInjFlatPf.zmod_ann (q : ℕ) [NeZero q] :
    ∀ a : ZMod q, ∃ b : ZMod q, b * a = 0 ∧ ∀ r : ZMod q, r * b = 0 → ∃ s, r = s * a := by sorry
