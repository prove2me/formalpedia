-- Prove2me | Theorems.hex_67.hex_56.Thm_UpperTheory_V_AlgebraTools_exists_cotInd_of_regular_quotient
-- name    : UpperTheory.V.AlgebraTools.exists_cotInd_of_regular_quotient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:14:53.762806+00:00
-- url     : https://prove2.me/theorems/67561809-6403-401f-ac72-508734d6e46e
-- title:
--   Algebra Tools: exists cot Ind of regular quotient
-- statement:
--   The Algebra Tools construction uses the exists cot Ind of regular quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotOfQuot.lean#L63-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotOfQuot.lean#L63-L113

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_d0.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotQuot
import Definitions.hex_8e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotExtend
import Definitions.hex_0c.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotOfQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.exists_cotInd_of_regular_quotient :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (I : Ideal R) [IsRegularLocalRing (R ⧸ I)],
      ∃ (r : ℕ) (x : Fin r → R), CotInd R x ∧ Ideal.span (Set.range x) = I := by sorry
