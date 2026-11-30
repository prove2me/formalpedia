-- Prove2me | Theorems.hex_c5.hex_38.Thm_UpperTheory_Reformulated_B_IrreducibleSubrep_irr_of_iso
-- name    : UpperTheory.Reformulated.B.IrreducibleSubrep.irr_of_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:10.236996+00:00
-- url     : https://prove2.me/theorems/c5383f61-29e2-47ba-9c23-b43c9e024c25
-- title:
--   Irreducible Subrep: irr of iso
-- statement:
--   The Irreducible Subrep construction uses the irr of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleSubrep.lean#L24-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleSubrep.lean#L24-L56

import Mathlib
import Definitions.hex_54.hex_ad.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleSubrep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IrreducibleSubrep.irr_of_iso :
    ∀ {Γ k : Type} [inst : Group Γ] [inst_1 : Field k] {n : ℕ} {r r' : Γ →* GL (Fin n) k},
      UpperTheory.Reformulated.B.IrreducibleSubrep.IsIrr r → UpperTheory.Reformulated.B.IrreducibleSubrep.RepIso r r' → UpperTheory.Reformulated.B.IrreducibleSubrep.IsIrr r' := by sorry
