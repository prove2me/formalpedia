-- Prove2me | Theorems.hex_8a.hex_f6.Thm_LateralTheory_E_LeafGlueGenericPf_fractionFieldToGenericStalk_algebraMap_eq
-- name    : LateralTheory.E.LeafGlueGenericPf.fractionFieldToGenericStalk_algebraMap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:39:38.380413+00:00
-- url     : https://prove2.me/theorems/8af62a36-9a4b-4799-b345-7ec3c075542b
-- title:
--   Leaf Glue Generic Pf: fraction Field To Generic Stalk algebra Map eq
-- statement:
--   The Leaf Glue Generic Pf construction uses the fraction Field To Generic Stalk algebra Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueGenericPf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueGenericPf.lean#L31-L33

import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Definitions.hex_62.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueGenericPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry.StructureSheaf CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueGenericPf

theorem LateralTheory.E.LeafGlueGenericPf.fractionFieldToGenericStalk_algebraMap_eq {A L : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [IsFractionRing A L] (a : A) :
    psi0 (L := L) (algebraMap A L a) = StructureSheaf.toStalk A (etaT A) a := by sorry
