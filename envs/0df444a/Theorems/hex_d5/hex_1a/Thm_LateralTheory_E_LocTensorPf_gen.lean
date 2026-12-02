-- Prove2me | Theorems.hex_d5.hex_1a.Thm_LateralTheory_E_LocTensorPf_gen
-- name    : LateralTheory.E.LocTensorPf.gen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:16.216487+00:00
-- url     : https://prove2.me/theorems/d51aa6e7-5800-5008-b307-bc3ca5d701a8
-- title:
--   Loc Tensor Pf: gen
-- statement:
--   The Loc Tensor Pf construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L131-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L131-L150

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf

theorem LateralTheory.E.LocTensorPf.gen {A X B Z : CommRingCat.{0}} {x : A ⟶ X} {b : A ⟶ B} {u : X ⟶ Z} {v : B ⟶ Z} (hp : IsPushout x b u v)
    (z : Z) : z ∈ Subring.closure (Set.range u.hom ∪ Set.range v.hom) := by sorry
