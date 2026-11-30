-- Prove2me | Theorems.hex_d8.hex_22.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_isIso_cokMap_f
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.isIso_cokMap_f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:31:40.568881+00:00
-- url     : https://prove2.me/theorems/d822db06-6caa-5311-9d6c-d1e0b25e0dd8
-- title:
--   Exc Sp: is Iso cok Map f
-- statement:
--   The Exc Sp construction uses the is Iso cok Map f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafConeCokPf.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafConeCokPf.lean#L8-L25

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Definitions.hex_9f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafConeCokPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.isIso_cokMap_f {R : Type} [CommRing R] {K L K' L' : Cx R} (f : K ⟶ L) (f' : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (comm : f ≫ b = a ≫ f') (n : ℤ)
    (h : IsIso (cokernel.map _ _ _ _ (sqw comm n))) : IsIso ((cokernel.map f f' a b comm).f n) := by sorry
