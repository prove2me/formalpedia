-- Prove2me | Theorems.hex_ce.hex_e1.Thm_P2M_LateralTheory_EtaleFoundations_ResBasicPf_res__eq_bc4f806946f8
-- name    : P2M_LateralTheory_EtaleFoundations_ResBasicPf_res__eq_bc4f806946f8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:48:13.991751+00:00
-- url     : https://prove2.me/theorems/cee15a8a-c841-5a51-8a81-101e5a0ba0cf
-- title:
--   P2 M Lateral Theory Etale Foundations Res Basic Pf res  eq bc4f806946f8: P2 M Lateral Theory Etale Foundations Res Basic Pf res  eq bc4f806946f8
-- statement:
--   The P2 M Lateral Theory Etale Foundations Res Basic Pf res  eq bc4f806946f8 construction uses the P2 M Lateral Theory Etale Foundations Res Basic Pf res  eq bc4f806946f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L16-L19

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

theorem P2M_LateralTheory_EtaleFoundations_ResBasicPf_res__eq_bc4f806946f8 (F : Shv R) : resι R F =
    (injectiveResolution F).ι.f 0 ≫ ((injectiveResolution F).cochainComplexXIso 0 0 rfl).inv := by sorry

alias «LateralTheory».«EtaleFoundations».«ResBasicPf».«resι_eq» := P2M_LateralTheory_EtaleFoundations_ResBasicPf_res__eq_bc4f806946f8
