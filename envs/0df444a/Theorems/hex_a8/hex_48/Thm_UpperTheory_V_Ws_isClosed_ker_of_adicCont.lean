-- Prove2me | Theorems.hex_a8.hex_48.Thm_UpperTheory_V_Ws_isClosed_ker_of_adicCont
-- name    : UpperTheory.V.Ws.isClosed_ker_of_adicCont
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:14:12.17525+00:00
-- url     : https://prove2.me/theorems/a848b571-c4d2-41d7-ba59-f0eeb349358f
-- title:
--   Ws: is Closed ker of adic Cont
-- statement:
--   The Ws construction uses the is Closed ker of adic Cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/NnDefs.lean#L91-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/NnDefs.lean#L91-L106

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_e6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Ws

theorem UpperTheory.V.Ws.isClosed_ker_of_adicCont {G R : Type} [Group G] [TopologicalSpace G] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ψ : G →* Rˣ) (hc : AdicCont (maximalIdeal R) fun g => ((ψ g : Rˣ) : R)) : IsClosed (ψ.ker : Set G) := by sorry
