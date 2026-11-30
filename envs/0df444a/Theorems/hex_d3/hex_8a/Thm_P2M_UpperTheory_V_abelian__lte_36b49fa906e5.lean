-- Prove2me | Theorems.hex_d3.hex_8a.Thm_P2M_UpperTheory_V_abelian__lte_36b49fa906e5
-- name    : P2M_UpperTheory_V_abelian__lte_36b49fa906e5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:00.376317+00:00
-- url     : https://prove2.me/theorems/d38a45b4-ba63-5b19-b9f8-aef1fa7c78f0
-- title:
--   P2 M Upper Theory V abelian  lte 36b49fa906e5: P2 M Upper Theory V abelian  lte 36b49fa906e5
-- statement:
--   The P2 M Upper Theory V abelian  lte 36b49fa906e5 construction uses the P2 M Upper Theory V abelian  lte 36b49fa906e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsUnitAddMem.lean#L109-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/LocalRingsCompletion/IsUnitAddMem.lean#L109-L126

import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton
import Definitions.hex_4a.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsUnitAddMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries IsLocalRing UpperTheory.V.abelian₂
open IsDiscreteValuationRing (addVal)
open scoped Pointwise TensorProduct Topology

theorem P2M_UpperTheory_V_abelian__lte_36b49fa906e5 :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (l : ℕ), l.Prime → (l : O) ∈ maximalIdeal O → ∀ u : oneUnits O,
      addVal O (l : O) < ((l - 1 : ℕ) : ℕ∞) * addVal O (pt u : O) → (∀ n : ℤ, addVal O (pt (u ^ n) : O) = addVal O (pt u : O) + addVal O (n : O)) := by sorry

alias «UpperTheory».«V».«abelian₂».«lte» := P2M_UpperTheory_V_abelian__lte_36b49fa906e5
