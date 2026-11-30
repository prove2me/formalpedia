-- Prove2me | Theorems.hex_d8.hex_74.Thm_LateralTheory_KummerTheory_BCPf_bcHom_fst
-- name    : LateralTheory.KummerTheory.BCPf.bcHom_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:51.089717+00:00
-- url     : https://prove2.me/theorems/d874973f-cdb0-4602-b12f-726c93c83674
-- title:
--   BCPf: bc Hom fst
-- statement:
--   The BCPf construction uses the bc Hom fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BcHomIsPullback.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/BcHomIsPullback.lean#L9-L12

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_8c.hex_cf.Def_Development_EtaleCohomology_KummerTheory_BcHomIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BCPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.BCPf.bcHom_fst {U X : Scheme.{0}} {R A : CommRingCat.{0}} (f : U ⟶ X) (p : X ⟶ Spec R) (r : U ⟶ Spec R)
    (e : f ≫ p = r) (s : R ⟶ A) :
    bcHom f p r e s ≫ pullback.fst p (Spec.map s) = pullback.fst r (Spec.map s) ≫ f := by sorry
