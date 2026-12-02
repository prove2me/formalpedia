-- Prove2me | Theorems.hex_c6.hex_29.Thm_LateralTheory_E_ChainsDiscCoprodPf_cofan_of_zero
-- name    : LateralTheory.E.ChainsDiscCoprodPf.cofan_of_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:04.128857+00:00
-- url     : https://prove2.me/theorems/c629950a-903e-5b38-944f-d03a00ed277c
-- title:
--   Chains Disc Coprod Pf: cofan of zero
-- statement:
--   The Chains Disc Coprod Pf construction uses the cofan of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainsDiscCoprodPf.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainsDiscCoprodPf.lean#L40-L43

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_e8.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_ChainsDiscCoprodPf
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
open LateralTheory LateralTheory.E LateralTheory.E.ChainsDiscCoprodPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.ChainsDiscCoprodPf.cofan_of_zero {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type} {A : ι → C} {B : C}
    (hA : ∀ j, IsZero (A j)) (hB : IsZero B) (f : ∀ j, A j ⟶ B) :
    Nonempty (IsColimit (Cofan.mk B f)) := by sorry
