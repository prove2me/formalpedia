-- Prove2me | Theorems.hex_76.hex_d8.Thm_UpperTheory_Reformulated_B_Yhd5_main
-- name    : UpperTheory.Reformulated.B.Yhd5.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:59.626175+00:00
-- url     : https://prove2.me/theorems/76d8fe7f-2128-49aa-854d-024461048679
-- title:
--   Yhd5: main
-- statement:
--   The Yhd5 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsSideAlt.lean#L3-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsSideAlt.lean#L3-L14

import Mathlib
import Definitions.hex_0b.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yhd5.main :
    ∀ {n : ℕ} {U : Set (Fin n → ℂ)} {ι : Type} (u : Finset ι) {f : ι → (Fin n → ℂ) → ℂ},
      (∀ i ∈ u, DifferentiableOn ℂ (f i) U) → DifferentiableOn ℂ (fun (t : Fin n → ℂ) ↦ ∏ i ∈ u, f i t) U := by sorry
