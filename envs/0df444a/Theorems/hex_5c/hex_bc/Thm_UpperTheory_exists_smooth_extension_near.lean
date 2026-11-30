-- Prove2me | Theorems.hex_5c.hex_bc.Thm_UpperTheory_exists_smooth_extension_near
-- name    : UpperTheory.exists_smooth_extension_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:48.656456+00:00
-- url     : https://prove2.me/theorems/5cbc2fc4-4e93-4a15-932b-3edccdac06f0
-- title:
--   Upper Theory: exists smooth extension near
-- statement:
--   The Upper Theory construction uses the exists smooth extension near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsSmoothExtensionNear.lean#L3-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsSmoothExtensionNear.lean#L3-L26

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmoothExtensionNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.exists_smooth_extension_near :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ∞} {U : Set E},
      IsOpen U → ∀ {F : E → V}, ContDiffOn ℝ (m : WithTop ℕ∞) F U → ∀ {x : E}, x ∈ U →
        ∃ G : E → V, ContDiff ℝ (m : WithTop ℕ∞) G ∧ G =ᶠ[nhds x] F := by sorry
