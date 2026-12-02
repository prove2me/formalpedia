-- Prove2me | Theorems.hex_6b.hex_7a.Thm_UpperTheory_V_AlgebraTools_Conn_iter
-- name    : UpperTheory.V.AlgebraTools.Conn.iter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:16:01.335708+00:00
-- url     : https://prove2.me/theorems/6b7af330-97c4-544f-9427-ff724fc61e19
-- title:
--   Conn: iter
-- statement:
--   The Conn construction uses the iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/IterCancel.lean#L43-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/IterCancel.lean#L43-L76

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_09.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_StepArith
import Definitions.hex_aa.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_CompDim
import Definitions.hex_a8.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IterCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn

theorem UpperTheory.V.AlgebraTools.Conn.iter :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R], CohenType R → ∀ (a : Ideal R) (s : Finset R) (k : ℕ),
      (∀ f ∈ s, f ∈ maximalIdeal R) → ConnOn a ((k + s.card : ℕ) : WithBot ℕ∞) →
      (∀ p ∈ a.minimalPrimes, ((k + s.card + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p)) →
      ConnOn (a ⊔ Ideal.span (s : Set R)) k := by sorry
