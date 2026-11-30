-- Prove2me | Theorems.hex_d6.hex_b2.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_res_usmul
-- name    : LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.res_usmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:17.675137+00:00
-- url     : https://prove2.me/theorems/d6b28bf4-e540-50f7-b0ad-af1aa38e138f
-- title:
--   Etale Tensor Triple Product Leibniz Separated: res usmul
-- statement:
--   The Etale Tensor Triple Product Leibniz Separated construction uses the res usmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductLeibnizOfSeparated.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductLeibnizOfSeparated.lean#L21-L23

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

theorem LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.res_usmul {R : Type} [CommRing R] {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (u : ℤˣ) (x : Sec F U) :
    Sec.res g (u • x) = u • Sec.res g x := by sorry
