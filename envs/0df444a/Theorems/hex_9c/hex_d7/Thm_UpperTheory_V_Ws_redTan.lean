-- Prove2me | Theorems.hex_9c.hex_d7.Thm_UpperTheory_V_Ws_redTan
-- name    : UpperTheory.V.Ws.redTan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:56:10.212137+00:00
-- url     : https://prove2.me/theorems/9cd7d7e5-f14f-5f32-be44-bac3eb564d82
-- title:
--   Ws: red Tan
-- statement:
--   The Ws construction uses the red Tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/RedTan.lean#L319-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/RedTan.lean#L319-L352

import Definitions.hex_97.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedTanFlow
import Definitions.hex_1e.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedTan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem UpperTheory.V.Ws.redTan :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (Φ : Fr O Γ) {k : Type} [Field k] (a : O →+* k), Φ.Ok a → ∀ d C : ℕ, Φ.Bounds a d C → ∀ c : PD Φ.ι Γ k, Φ.IsRes a c → Φ.Good a c → ∀ S ∈ redTypes, Supp S c.r →
      Module.rank k (Submodule.span k (Φ.Tan S c)) ≤ d + 20 * C := by sorry
