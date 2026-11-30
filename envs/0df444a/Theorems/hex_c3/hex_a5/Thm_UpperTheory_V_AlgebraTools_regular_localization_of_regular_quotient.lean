-- Prove2me | Theorems.hex_c3.hex_a5.Thm_UpperTheory_V_AlgebraTools_regular_localization_of_regular_quotient
-- name    : UpperTheory.V.AlgebraTools.regular_localization_of_regular_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:24.346266+00:00
-- url     : https://prove2.me/theorems/c3a5143d-d37b-5d78-97ac-ea617d2b7ac2
-- title:
--   Algebra Tools: regular localization of regular quotient
-- statement:
--   The Algebra Tools construction uses the regular localization of regular quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaRegPrime.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaRegPrime.lean#L9-L21

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_0c.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotOfQuot
import Definitions.hex_18.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotLoc
import Definitions.hex_d0.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotQuot
import Definitions.hex_2d.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaRegPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.regular_localization_of_regular_quotient :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (p : Ideal R) [p.IsPrime] [IsRegularLocalRing (R ⧸ p)],
      IsRegularLocalRing (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) + ringKrullDim (R ⧸ p) = ringKrullDim R := by sorry
