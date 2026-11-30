-- Prove2me | Theorems.hex_84.hex_5c.Thm_LateralTheory_EtaleFoundations_TensTriFamPf_lift_single
-- name    : LateralTheory.EtaleFoundations.TensTriFamPf.lift_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:34.151176+00:00
-- url     : https://prove2.me/theorems/845c00e9-bb54-528d-8d72-19a2876b21b0
-- title:
--   Tens Tri Fam Pf: lift single
-- statement:
--   The Tens Tri Fam Pf construction uses the lift single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductFamilyOfGluing.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorTripleProductFamilyOfGluing.lean#L62-L67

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

theorem LateralTheory.EtaleFoundations.TensTriFamPf.lift_single (τ : Pair I J T) (U : Scheme.{0}) (s t st : ℤ) (h1 : s + t = st) (a : Sec (I.X s) U)
    (b : Sec (J.X t) U) :
    τ.lift U st (DirectSum.of _ (⟨(s, t), h1⟩ : {p : ℤ × ℤ // p.1 + p.2 = st}) (a ⊗ₜ[ULift.{1} R] b)) =
      τ.mul U s t st h1 a b := by sorry
