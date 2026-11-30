-- Prove2me | Theorems.hex_c8.hex_80.Thm_UpperTheory_V_AlgebraTools_Conn_formsAR
-- name    : UpperTheory.V.AlgebraTools.Conn.formsAR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:13:57.772237+00:00
-- url     : https://prove2.me/theorems/c8800fec-a321-4d0f-9338-f728cd215ea4
-- title:
--   Conn: forms AR
-- statement:
--   The Conn construction uses the forms AR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/FormsAR.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/FormsAR.lean#L56-L71

import Mathlib
import Definitions.hex_4f.hex_7e.Def_ReciprocityTheory_CommutativeAlgebra_ChainConnInDim
import Definitions.hex_ba.hex_4d.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_IsSaturatedChain
import Definitions.hex_dd.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_IsWeaklyRegularPairModOneLeft
import Definitions.hex_fc.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ConnectedPrimeFields_FormsAR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools.Conn

theorem UpperTheory.V.AlgebraTools.Conn.formsAR :
    ∀ {A M : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
      [Module.IsTorsionFree A M] (I : Ideal A), ∃ k : ℕ, ∀ (n : ℕ) (m : M),
        (∀ l : Module.Dual A M, l m ∈ I ^ (n + k)) → m ∈ I ^ n • (⊤ : Submodule A M) := by sorry
