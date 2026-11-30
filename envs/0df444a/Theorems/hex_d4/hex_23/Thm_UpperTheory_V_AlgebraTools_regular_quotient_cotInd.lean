-- Prove2me | Theorems.hex_d4.hex_23.Thm_UpperTheory_V_AlgebraTools_regular_quotient_cotInd
-- name    : UpperTheory.V.AlgebraTools.regular_quotient_cotInd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:11.895804+00:00
-- url     : https://prove2.me/theorems/d4237897-c54a-4e22-b00d-a932957a62c7
-- title:
--   Algebra Tools: regular quotient cot Ind
-- statement:
--   The Algebra Tools construction uses the regular quotient cot Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotQuot.lean#L8-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotQuot.lean#L8-L68

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_8e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotExtend
import Definitions.hex_d0.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.regular_quotient_cotInd :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (κ : Type) [Fintype κ] (x : κ → R), CotInd R x →
      IsRegularLocalRing (R ⧸ Ideal.span (Set.range x)) ∧
      ringKrullDim (R ⧸ Ideal.span (Set.range x)) + (Fintype.card κ : ℕ) = ringKrullDim R ∧
      (Ideal.span (Set.range x)).IsPrime := by sorry
