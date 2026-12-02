-- Prove2me | Theorems.hex_c9.hex_1a.Thm_UpperTheory_V_AlgebraTools_Conn_step
-- name    : UpperTheory.V.AlgebraTools.Conn.step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:16:07.692156+00:00
-- url     : https://prove2.me/theorems/c91ab2d5-9e43-58d8-be88-b62e9264b8d0
-- title:
--   Conn: step
-- statement:
--   The Conn construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/StepArith.lean#L40-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/StepArith.lean#L40-L101

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_fc.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_WithBotAddOneLeAddTwo
import Definitions.hex_ae.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_DimLeOfForall
import Definitions.hex_09.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_StepArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn

theorem UpperTheory.V.AlgebraTools.Conn.step :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R], CohenType R → ∀ (a : Ideal R) (f : R) (k : ℕ),
      f ∈ maximalIdeal R → ConnOn a ((k + 1 : ℕ) : WithBot ℕ∞) →
      (∀ p ∈ a.minimalPrimes, (k : WithBot ℕ∞) + 2 ≤ ringKrullDim (R ⧸ p)) → ConnOn (a ⊔ Ideal.span {f}) k := by sorry
