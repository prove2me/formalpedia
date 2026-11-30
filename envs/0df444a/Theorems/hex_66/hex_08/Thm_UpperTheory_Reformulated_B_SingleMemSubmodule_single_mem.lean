-- Prove2me | Theorems.hex_66.hex_08.Thm_UpperTheory_Reformulated_B_SingleMemSubmodule_single_mem
-- name    : UpperTheory.Reformulated.B.SingleMemSubmodule.single_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:57.900971+00:00
-- url     : https://prove2.me/theorems/6608972f-5693-4578-bcce-16d644873c52
-- title:
--   Single Mem Submodule: single mem
-- statement:
--   The Single Mem Submodule construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SingleMemSubmodule.lean#L3-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SingleMemSubmodule.lean#L3-L54

import Mathlib
import Definitions.hex_15.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SingleMemSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SingleMemSubmodule.single_mem :
    ∀ {K : Type} [inst : Field K] (d : Fin (3 : ℕ) → K),
    Function.Injective d →
      ∀ (W : Submodule K (Fin (3 : ℕ) → K)),
        (∀ v ∈ W, (Matrix.diagonal d).mulVec v ∈ W) →
          ∀ {v : Fin (3 : ℕ) → K}, v ∈ W → ∀ {i : Fin (3 : ℕ)}, v i ≠ (0 : K) → Pi.single i (1 : K) ∈ W := by sorry
