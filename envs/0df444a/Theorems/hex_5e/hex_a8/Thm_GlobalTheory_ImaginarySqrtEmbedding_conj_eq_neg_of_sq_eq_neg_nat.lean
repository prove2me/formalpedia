-- Prove2me | Theorems.hex_5e.hex_a8.Thm_GlobalTheory_ImaginarySqrtEmbedding_conj_eq_neg_of_sq_eq_neg_nat
-- name    : GlobalTheory.ImaginarySqrtEmbedding.conj_eq_neg_of_sq_eq_neg_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:06:23.226672+00:00
-- url     : https://prove2.me/theorems/5ea8ce5f-66f5-53ed-8ff8-336580a8496e
-- title:
--   Imaginary Sqrt Embedding: conj eq neg of sq eq neg nat
-- statement:
--   The Imaginary Sqrt Embedding construction uses the conj eq neg of sq eq neg nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ConjEqNegOfSqEqNegNat.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ConjEqNegOfSqEqNegNat.lean#L11-L28

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ConjEqNegOfSqEqNegNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ImaginarySqrtEmbedding
open NumberField

theorem GlobalTheory.ImaginarySqrtEmbedding.conj_eq_neg_of_sq_eq_neg_nat (z : ℂ) (d : ℕ) (h : z ^ 2 = -(d : ℂ)) :
    starRingEnd ℂ z = -z := by sorry
