-- Prove2me | Theorems.hex_67.hex_0b.Thm_Formalism_L2_G_Pend_exists_coprime_pow_eq_one
-- name    : Formalism.L2.G.Pend.exists_coprime_pow_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:47:06.786694+00:00
-- url     : https://prove2.me/theorems/670b8aed-9d67-56ad-9a28-f1ed6cac339f
-- title:
--   Pend: exists coprime pow eq one
-- statement:
--   The Pend construction uses the exists coprime pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L60-L70

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.L2.G.Pend.exists_coprime_pow_eq_one {y : kb p} (hy : y ≠ 0) : ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ y ^ m = 1 := by sorry
