-- Prove2me | Theorems.hex_52.hex_ca.Thm_UpperTheory_Reformulated_B_IrreducibleInvariantSubspaces_irr_conj
-- name    : UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.irr_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:17.17605+00:00
-- url     : https://prove2.me/theorems/52ca2aea-6aa3-422f-8864-7a5e5982a698
-- title:
--   Irreducible Invariant Subspaces: irr conj
-- statement:
--   The Irreducible Invariant Subspaces construction uses the irr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleInvariantSubspaces.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleInvariantSubspaces.lean#L19-L49

import Mathlib
import Definitions.hex_86.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleInvariantSubspaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.irr_conj :
    ∀ {k : Type} [inst : Field k] {Γ : Type} [inst_1 : Group Γ] {n : ℕ} (r r' : Γ →* GL (Fin n) k) (g : GL (Fin n) k),
      (∀ (x : Γ), (r' : Γ → GL (Fin n) k) x = g * (r : Γ → GL (Fin n) k) x * g⁻¹) →
        UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.IsIrr r' → UpperTheory.Reformulated.B.IrreducibleInvariantSubspaces.IsIrr r := by sorry
