-- Prove2me | Theorems.hex_74.hex_c5.Thm_UpperTheory_V_Cu_ReductionTangentLimit_characters_agree_at_local_of_typeA
-- name    : UpperTheory.V.Cu.ReductionTangentLimit.characters_agree_at_local_of_typeA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:54.480487+00:00
-- url     : https://prove2.me/theorems/74c5c92a-ffec-55d7-9e37-5f31e5bdfee4
-- title:
--   Reduction Tangent Limit: characters agree at local of type A
-- statement:
--   The Reduction Tangent Limit construction uses the characters agree at local of type A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PRedTanA.lean#L55-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PRedTanA.lean#L55-L68

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Definitions.hex_a8.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PRedTanA
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Cu
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.ReductionTangentLimit

theorem UpperTheory.V.Cu.ReductionTangentLimit.characters_agree_at_local_of_typeA {O Γ : Type} [CommRing O] [Group Γ] {Φ : Fr O Γ} {k : Type} [Field k] {a : O →+* k} {c : PD Φ.ι Γ k}
    (hp : Φ.IsPair a c) (h : Φ.Res a c) (hA : InA c) (v : Φ.ι) (s : Γ) (hs : s ∈ Φ.Gv v) :
    a (Φ.χ 0 s) = a (Φ.χ 1 s) := by sorry
