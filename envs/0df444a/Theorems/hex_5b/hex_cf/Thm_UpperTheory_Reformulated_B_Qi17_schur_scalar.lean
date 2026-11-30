-- Prove2me | Theorems.hex_5b.hex_cf.Thm_UpperTheory_Reformulated_B_Qi17_schur_scalar
-- name    : UpperTheory.Reformulated.B.Qi17.schur_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:49.122555+00:00
-- url     : https://prove2.me/theorems/5bcff084-12ee-4ccc-8283-eb48a9d44be6
-- title:
--   Qi17: schur scalar
-- statement:
--   The Qi17 construction uses the schur scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchurScalar.lean#L19-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchurScalar.lean#L19-L56

import Mathlib
import Definitions.hex_1d.hex_91.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchurScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi17.schur_scalar :
    ∀ {Γ k : Type} [inst : Group Γ] [inst_1 : Field k] [IsAlgClosed k] {n : ℕ} (r : Γ →* GL (Fin n) k),
      UpperTheory.Reformulated.B.Qi17.IsIrr r →
        ∀ (g : GL (Fin n) k),
          (∀ (s : Γ), (r : Γ → GL (Fin n) k) s * g = g * (r : Γ → GL (Fin n) k) s) →
            ∃ (c : kˣ), (↑g : Matrix (Fin n) (Fin n) k) = (↑c : k) • (1 : Matrix (Fin n) (Fin n) k) := by sorry
