-- Prove2me | Theorems.hex_bf.hex_14.Thm_LateralTheory_E_LeafZModInjFlatPf_flat_of_injective_of_ann
-- name    : LateralTheory.E.LeafZModInjFlatPf.flat_of_injective_of_ann
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:15.20742+00:00
-- url     : https://prove2.me/theorems/bf140a91-d25d-5ea0-96db-120309083a96
-- title:
--   Leaf ZMod Inj Flat Pf: flat of injective of ann
-- statement:
--   The Leaf ZMod Inj Flat Pf construction uses the flat of injective of ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafZModInjFlatPf.lean#L9-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafZModInjFlatPf.lean#L9-L58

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

theorem LateralTheory.E.LeafZModInjFlatPf.flat_of_injective_of_ann {R : Type v} [CommRing R] [IsPrincipalIdealRing R]
    (hP : ∀ a : R, ∃ b : R, b * a = 0 ∧ ∀ r : R, r * b = 0 → ∃ s : R, r = s * a)
    (M : Type v) [AddCommGroup M] [Module R M] (hM : Module.Injective R M) :
    Module.Flat R M := by sorry
