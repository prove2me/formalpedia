-- Prove2me | Theorems.hex_6c.hex_f7.Thm_LateralTheory_KummerTheory_S0_gmap_app
-- name    : LateralTheory.KummerTheory.S0.gmap_app
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:26.564993+00:00
-- url     : https://prove2.me/theorems/6cf763cf-fb11-58e2-a315-a84e158b0a07
-- title:
--   S0: gmap app
-- statement:
--   The S0 construction uses the gmap app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleNormalizedFreeChainsDifferentialOneZeroEqZe.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/EtaleNormalizedFreeChainsDifferentialOneZeroEqZe.lean#L26-L31

import Definitions.hex_32.hex_f9.Def_Development_EtaleCohomology_KummerTheory_OneExPf
import Definitions.hex_76.hex_6d.Def_Development_EtaleCohomology_KummerTheory_EtaleNormalizedFreeChainsDifferentialOneZeroEqZe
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.S0
variable (R : Type) [CommRing R] (F : Shv R) (X : Scheme.{0})

theorem LateralTheory.KummerTheory.S0.gmap_app (s : Sec F X) (U : Scheme.{0}) (x : U ⟶ X) :
    ((gmap R F X s).hom.app (op U)).hom (freeGen R (yoneda.obj X) U x) = Sec.res x s := by sorry
