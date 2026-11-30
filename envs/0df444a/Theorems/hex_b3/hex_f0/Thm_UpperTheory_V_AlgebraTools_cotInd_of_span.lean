-- Prove2me | Theorems.hex_b3.hex_f0.Thm_UpperTheory_V_AlgebraTools_cotInd_of_span
-- name    : UpperTheory.V.AlgebraTools.cotInd_of_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:57.440427+00:00
-- url     : https://prove2.me/theorems/b3f04235-9a51-57cd-a92c-03acc891545f
-- title:
--   Algebra Tools: cot Ind of span
-- statement:
--   The Algebra Tools construction uses the cot Ind of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotOfSpan.lean#L6-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotOfSpan.lean#L6-L24

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_75.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.cotInd_of_span :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (κ : Type) [Fintype κ] (x : κ → R),
      Ideal.span (Set.range x) = maximalIdeal R → Fintype.card κ ≤ (maximalIdeal R).spanFinrank → CotInd R x := by sorry
