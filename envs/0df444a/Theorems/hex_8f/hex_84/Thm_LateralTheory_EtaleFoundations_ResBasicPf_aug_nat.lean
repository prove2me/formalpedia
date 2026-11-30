-- Prove2me | Theorems.hex_8f.hex_84.Thm_LateralTheory_EtaleFoundations_ResBasicPf_aug_nat
-- name    : LateralTheory.EtaleFoundations.ResBasicPf.aug_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:48:27.838902+00:00
-- url     : https://prove2.me/theorems/8f84b69f-c63c-569e-9f58-9ba6dc1c2d38
-- title:
--   Res Basic Pf: aug nat
-- statement:
--   The Res Basic Pf construction uses the aug nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L45-L47

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResBasicPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.ResBasicPf.aug_nat {F G : Shv R} (φ : F ⟶ G) :
    resAug F ≫ resMap R φ = (CochainComplex.singleFunctor (Shv R) 0).map φ ≫ resAug G := by sorry
