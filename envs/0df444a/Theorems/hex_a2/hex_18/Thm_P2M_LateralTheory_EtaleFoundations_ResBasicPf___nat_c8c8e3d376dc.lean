-- Prove2me | Theorems.hex_a2.hex_18.Thm_P2M_LateralTheory_EtaleFoundations_ResBasicPf___nat_c8c8e3d376dc
-- name    : P2M_LateralTheory_EtaleFoundations_ResBasicPf___nat_c8c8e3d376dc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:54.422311+00:00
-- url     : https://prove2.me/theorems/a218abb7-0f4c-57ae-94ff-fd7078d6becf
-- title:
--   P2 M Lateral Theory Etale Foundations Res Basic Pf   nat c8c8e3d376dc: P2 M Lateral Theory Etale Foundations Res Basic Pf   nat c8c8e3d376dc
-- statement:
--   The P2 M Lateral Theory Etale Foundations Res Basic Pf   nat c8c8e3d376dc construction uses the P2 M Lateral Theory Etale Foundations Res Basic Pf   nat c8c8e3d376dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean#L49-L56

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

theorem P2M_LateralTheory_EtaleFoundations_ResBasicPf___nat_c8c8e3d376dc {F G : Shv R} (φ : F ⟶ G) : resι R F ≫ (resMap R φ).f 0 = φ ≫ resι R G := by sorry

alias «LateralTheory».«EtaleFoundations».«ResBasicPf».«ι_nat» := P2M_LateralTheory_EtaleFoundations_ResBasicPf___nat_c8c8e3d376dc
