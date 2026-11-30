-- Prove2me | Theorems.hex_87.hex_6c.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_mraw_eq
-- name    : LateralTheory.EtaleFoundations.TensTriFamPf.mraw_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:35.042627+00:00
-- url     : https://prove2.me/theorems/876c7886-b2a4-5a75-b3e0-021581798d81
-- title:
--   Tens Tri Fam Pf: mraw eq
-- statement:
--   The Tens Tri Fam Pf construction uses the mraw eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductFamilyOfGluing.lean#L187-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductFamilyOfGluing.lean#L187-L195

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

theorem LateralTheory.EtaleFoundations.TensTriFamPf.mraw_eq (U : Scheme.{0}) (s t u st tu w : ℤ) (h1 : s + t = st) (h2 : st + u = w) (h3 : t + u = tu)
    (h4 : s + tu = w) (a : Sec (I.X s) U) (b : Sec (J.X t) U) (c : Sec (K.X u) U) :
    mraw hg τ hτ μ' ν' U st u w h2 (τ.mul U s t st h1 a b) c = ν'.mul U s tu w h4 a (μ'.mul U t u tu h3 b c) := by sorry
