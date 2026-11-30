-- Prove2me | Theorems.hex_d8.hex_fa.Thm_UpperTheory_V_AlgebraTools_Conn_drop
-- name    : UpperTheory.V.AlgebraTools.Conn.drop
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:14:00.06065+00:00
-- url     : https://prove2.me/theorems/d8fa89b0-9e75-4c91-8f0b-bb5ff798b4a2
-- title:
--   Conn: drop
-- statement:
--   The Conn construction uses the drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/MaxNotMemMinimalPrimes.lean#L40-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/MaxNotMemMinimalPrimes.lean#L40-L78

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_5d.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_MaxNotMemMinimalPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn

theorem UpperTheory.V.AlgebraTools.Conn.drop :
    ∀ {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra A R]
      [Algebra.IsIntegral A R] (S : Finset (Ideal R)), (∀ I ∈ S, 0 < ringKrullDim (R ⧸ I)) →
      ∃ x ∈ maximalIdeal A, ∀ I ∈ S, ringKrullDim (R ⧸ (I ⊔ Ideal.span {algebraMap A R x})) + 1 = ringKrullDim (R ⧸ I) := by sorry
