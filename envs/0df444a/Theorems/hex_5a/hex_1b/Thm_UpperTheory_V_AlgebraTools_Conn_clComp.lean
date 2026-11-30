-- Prove2me | Theorems.hex_5a.hex_1b.Thm_UpperTheory_V_AlgebraTools_Conn_clComp
-- name    : UpperTheory.V.AlgebraTools.Conn.clComp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:20:16.734371+00:00
-- url     : https://prove2.me/theorems/5a1b9b6f-1ffb-5a8a-ab60-9205423232d8
-- title:
--   Conn: cl Comp
-- statement:
--   The Conn construction uses the cl Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/ClComp.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/ClComp.lean#L21-L42

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_4a.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_Cohen
import Definitions.hex_aa.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_CompDim
import Definitions.hex_26.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_ClComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn

theorem UpperTheory.V.AlgebraTools.Conn.clComp :
    ∀ {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
      [CommRing R] [IsLocalRing R] [Algebra O R] [IrreducibleSpace (PrimeSpectrum R)], UpperTheory.V.CA.IsCL O R → ∀ (a q : Ideal R) (h : ℕ),
      ReciprocityTheory.CA.AraLE a h → q ∈ a.minimalPrimes → ringKrullDim R ≤ ringKrullDim (R ⧸ q) + h := by sorry
