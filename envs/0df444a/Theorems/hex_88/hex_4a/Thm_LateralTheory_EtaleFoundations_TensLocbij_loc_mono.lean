-- Prove2me | Theorems.hex_88.hex_4a.Thm_LateralTheory_EtaleFoundations_TensLocbij_loc_mono
-- name    : LateralTheory.EtaleFoundations.TensLocbij.loc_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:26:10.959166+00:00
-- url     : https://prove2.me/theorems/884a7ab8-68fd-5ce8-81fd-45229e5de538
-- title:
--   Tens Locbij: loc mono
-- statement:
--   The Tens Locbij construction uses the loc mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorLocallyBijectiveHolds.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorLocallyBijectiveHolds.lean#L9-L12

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

theorem LateralTheory.EtaleFoundations.TensLocbij.loc_mono {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : Loc U P)
    (hPQ : ∀ V g, P V g → Q V g) : Loc U Q := by sorry
