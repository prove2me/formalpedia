-- Prove2me | Theorems.hex_95.hex_c9.Thm_LateralTheory_KummerTheory_DerDictPf_isoL_nat
-- name    : LateralTheory.KummerTheory.DerDictPf.isoL_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:33.892605+00:00
-- url     : https://prove2.me/theorems/95c9e919-7168-400a-bcef-5acadf5538c6
-- title:
--   Der Dict Pf: iso L nat
-- statement:
--   The Der Dict Pf construction uses the iso L nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L25-L37

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_aa.hex_3c.Def_Development_EtaleCohomology_KummerTheory_DerDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DerDictPf
variable (R : Type) [CommRing R] [HasDerivedCategory (Shv R)]

theorem LateralTheory.KummerTheory.DerDictPf.isoL_nat (hres : LateralTheory.EtaleFoundations.EtaleInjectiveResolutionBasicProperties) {F G : Shv R} (φ : F ⟶ G) :
    DerivedCategory.Q.map (resMap R φ) ≫ (isoL R hres G).hom =
      (isoL R hres F).hom ≫ (DerivedCategory.singleFunctor (Shv R) 0).map φ := by sorry
