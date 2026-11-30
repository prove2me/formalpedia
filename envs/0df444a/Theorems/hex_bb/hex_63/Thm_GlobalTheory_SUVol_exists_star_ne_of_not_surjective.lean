-- Prove2me | Theorems.hex_bb.hex_63.Thm_GlobalTheory_SUVol_exists_star_ne_of_not_surjective
-- name    : GlobalTheory.SUVol.exists_star_ne_of_not_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:39.763249+00:00
-- url     : https://prove2.me/theorems/bb63d402-55c5-4fc7-b755-786902717a37
-- title:
--   SUVol: exists star ne of not surjective
-- statement:
--   The SUVol construction uses the exists star ne of not surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorLowerBound.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorLowerBound.lean#L50-L67

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Definitions.hex_af.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.SUVol
open Matrix
open GlobalTheory GlobalTheory.SUVol

theorem GlobalTheory.SUVol.exists_star_ne_of_not_surjective {K A : Type*} [Field K] [Finite K] [StarRing K]
    (f : A → K) (hadd : ∀ x : K, ∃ a, f a = x + star x) (hmul : ∀ x : K, ∃ a, f a = x * star x)
    (hf : ¬ Function.Surjective f) : ∃ a : K, star a ≠ a := by sorry
