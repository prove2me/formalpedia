-- Prove2me | Theorems.hex_81.hex_fa.Thm_UpperTheory_isOpen_right_invariance
-- name    : UpperTheory.isOpen_right_invariance
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:42.087573+00:00
-- url     : https://prove2.me/theorems/81fa2b46-372a-45c4-bd27-f50ade72ca16
-- title:
--   Upper Theory: is Open right invariance
-- statement:
--   The Upper Theory construction uses the is Open right invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenRightInvariance.lean#L3-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsOpenRightInvariance.lean#L3-L30

import Mathlib
import Definitions.hex_9d.hex_c7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsOpenRightInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.isOpen_right_invariance :
    ∀ {H F G : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group F] [TopologicalSpace F] [Group G]
        (ι : H →* F) (f : F →* G) (U : Subgroup F) (φ : G → ℂ), Continuous ι → IsOpen (U : Set F) →
        (∀ u ∈ U, ∀ g, φ (g * f u) = φ g) → IsOpen {h : H | (fun x => φ (x * f (ι h))) = φ} := by sorry
