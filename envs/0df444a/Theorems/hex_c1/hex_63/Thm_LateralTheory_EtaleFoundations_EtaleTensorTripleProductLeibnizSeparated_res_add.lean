-- Prove2me | Theorems.hex_c1.hex_63.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_res_add
-- name    : LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.res_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:13.781133+00:00
-- url     : https://prove2.me/theorems/c163ca84-9df9-5b41-8d41-9bc1fd9dcdbf
-- title:
--   Etale Tensor Triple Product Leibniz Separated: res add
-- statement:
--   The Etale Tensor Triple Product Leibniz Separated construction uses the res add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductLeibnizOfSeparated.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductLeibnizOfSeparated.lean#L18-L19

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_80.hex_2c.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductLeibnizOfSeparated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated

theorem LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.res_add {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (x y : Sec F U) :
    Sec.res g (x + y) = Sec.res g x + Sec.res g y := by sorry
