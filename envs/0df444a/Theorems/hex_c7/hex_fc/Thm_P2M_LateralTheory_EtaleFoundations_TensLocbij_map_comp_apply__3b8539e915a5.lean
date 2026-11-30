-- Prove2me | Theorems.hex_c7.hex_fc.Thm_P2M_LateralTheory_EtaleFoundations_TensLocbij_map_comp_apply__3b8539e915a5
-- name    : P2M_LateralTheory_EtaleFoundations_TensLocbij_map_comp_apply__3b8539e915a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:45.875448+00:00
-- url     : https://prove2.me/theorems/c7fc2e49-56eb-5549-bb7f-ad9171f75f8e
-- title:
--   P2 M Lateral Theory Etale Foundations Tens Locbij map comp apply  3b8539e915a5: P2 M Lateral Theory Etale Foundations Tens Locbij map comp apply  3b8539e915a5
-- statement:
--   The P2 M Lateral Theory Etale Foundations Tens Locbij map comp apply  3b8539e915a5 construction uses the P2 M Lateral Theory Etale Foundations Tens Locbij map comp apply  3b8539e915a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorLocallyBijectiveHolds.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorLocallyBijectiveHolds.lean#L21-L24

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ff.hex_a8.Def_Development_EtaleCohomology_TateTwists_TensorLocallyBijective
import Definitions.hex_ad.hex_b2.Def_Development_EtaleCohomology_TateTwists_TensorLocallyBijectiveHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensLocbij

theorem P2M_LateralTheory_EtaleFoundations_TensLocbij_map_comp_apply__3b8539e915a5 (R : Type) [CommRing R] (P : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    {U V W : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U) (p : P.obj (op U)) :
    (P.map (k ≫ g).op).hom p = (P.map k.op).hom ((P.map g.op).hom p) := by sorry

alias «LateralTheory».«EtaleFoundations».«TensLocbij».«map_comp_apply'» := P2M_LateralTheory_EtaleFoundations_TensLocbij_map_comp_apply__3b8539e915a5
