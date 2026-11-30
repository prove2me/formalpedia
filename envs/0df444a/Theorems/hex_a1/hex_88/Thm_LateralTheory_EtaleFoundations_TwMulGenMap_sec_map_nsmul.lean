-- Prove2me | Theorems.hex_a1.hex_88.Thm_LateralTheory_EtaleFoundations_TwMulGenMap_sec_map_nsmul
-- name    : LateralTheory.EtaleFoundations.TwMulGenMap.sec_map_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:54:07.697255+00:00
-- url     : https://prove2.me/theorems/a1880b42-4239-5c14-8525-6a2728d444a2
-- title:
--   Tw Mul Gen Map: sec map nsmul
-- statement:
--   The Tw Mul Gen Map construction uses the sec map nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationGeneratorMapOfSectio.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationGeneratorMapOfSectio.lean#L25-L26

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_3f.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationGeneratorMapOfSectio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwMulGenMap

theorem LateralTheory.EtaleFoundations.TwMulGenMap.sec_map_nsmul {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (n : ℕ)
    (x : Sec F U) : Sec.map φ (n • x) = n • Sec.map φ x := by sorry
