-- Prove2me | Theorems.hex_ca.hex_97.Thm_LateralTheory_KummerTheory_DerDictPf_jIso_nat
-- name    : LateralTheory.KummerTheory.DerDictPf.jIso_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:24.504179+00:00
-- url     : https://prove2.me/theorems/ca9760a9-11cf-5ec8-a77b-6070f974e6af
-- title:
--   Der Dict Pf: j Iso nat
-- statement:
--   The Der Dict Pf construction uses the j Iso nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/DerDictPf.lean#L45-L56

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

theorem LateralTheory.KummerTheory.DerDictPf.jIso_nat (hres : LateralTheory.EtaleFoundations.EtaleInjectiveResolutionBasicProperties) {F G : Shv R} (φ : F ⟶ G) (n : ℤ) :
    DerivedCategory.Qh.map ((HomotopyCategory.quotient (Shv R) _).map ((resMap R φ)⟦n⟧')) ≫ (jIso R hres G n).hom =
      (jIso R hres F n).hom ≫ ((DerivedCategory.singleFunctor (Shv R) 0).map φ)⟦n⟧' := by sorry
