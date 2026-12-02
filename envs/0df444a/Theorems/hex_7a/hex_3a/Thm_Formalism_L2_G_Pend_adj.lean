-- Prove2me | Theorems.hex_7a.hex_3a.Thm_Formalism_L2_G_Pend_adj
-- name    : Formalism.L2.G.Pend.adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:16:57.890175+00:00
-- url     : https://prove2.me/theorems/7a3a28ce-f13c-5946-a661-09d3f4e0590c
-- title:
--   Pend: adj
-- statement:
--   The Pend construction uses the adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L103-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L103-L139

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Classical
variable {Γ A K : Type} [Group Γ] [Field K] [CharZero K] (sm : Γ → A → A)
  (h1 : ∀ a, sm 1 a = a) (hm : ∀ γ γ' a, sm (γ * γ') a = sm γ (sm γ' a))
include h1 hm

theorem Formalism.L2.G.Pend.adj (S : A → Prop) (Rp : Finset A) (hRp : ∀ a ∈ Rp, S a)
    (hex : ∀ a, S a → ∃! a0, a0 ∈ Rp ∧ ∃ γ, a = sm γ a0)
    (hst : ∀ a, S a → 0 < Nat.card {γ : Γ // sm γ a = a})
    (R : A → A → Prop) (hR : ∀ γ a b, R a b → R (sm γ a) (sm γ b)) (hRS : ∀ a b, R a b → (S a ↔ S b))
    (up dn : A → Finset A) (hup : ∀ a, S a → ∀ b, b ∈ up a ↔ R a b) (hdn : ∀ b, S b → ∀ a, a ∈ dn b ↔ R a b)
    (φ : A → A → K) (hφ : ∀ γ a b, φ (sm γ a) (sm γ b) = φ a b) :
    ∑ a ∈ Rp, (Nat.card {γ : Γ // sm γ a = a} : K)⁻¹ * ∑ b ∈ up a, φ a b =
      ∑ b ∈ Rp, (Nat.card {γ : Γ // sm γ b = b} : K)⁻¹ * ∑ a ∈ dn b, φ a b := by sorry
