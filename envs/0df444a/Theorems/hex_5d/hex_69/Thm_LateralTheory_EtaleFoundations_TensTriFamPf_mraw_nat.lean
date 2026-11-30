-- Prove2me | Theorems.hex_5d.hex_69.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_mraw_nat
-- name    : LateralTheory.EtaleFoundations.TensTriFamPf.mraw_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:42.870232+00:00
-- url     : https://prove2.me/theorems/5d694873-bbbb-535b-9b9e-d576a5f73973
-- title:
--   Tens Tri Fam Pf: mraw nat
-- statement:
--   The Tens Tri Fam Pf construction uses the mraw nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductFamilyOfGluing.lean#L179-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductFamilyOfGluing.lean#L179-L185

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_90.hex_a0.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductOfFamilyAndLeibniz
import Definitions.hex_e0.hex_f1.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductFamilyOfGluing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensTriFamPf
variable {R : Type} [CommRing R]
variable {I J K T M L : Cx R}
variable (hg : SecGlue) (τ : Pair I J T) (hτ : τ.IsTensor) (μ' : Pair J K M) (ν' : Pair I M L)

theorem LateralTheory.EtaleFoundations.TensTriFamPf.mraw_nat {V U : Scheme.{0}} (g' : V ⟶ U) {st u w : ℤ} {h2 : st + u = w} (a : Sec (T.X st) U) (c : Sec (K.X u) U) :
    Sec.res g' (mraw hg τ hτ μ' ν' U st u w h2 a c) = mraw hg τ hτ μ' ν' V st u w h2 (Sec.res g' a) (Sec.res g' c) := by sorry
