-- Prove2me | Theorems.hex_c2.hex_df.Thm_Formalism_L2_G_Pend_adj_level
-- name    : Formalism.L2.G.Pend.adj_level
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:20.528731+00:00
-- url     : https://prove2.me/theorems/c2dfa6ea-5d04-50d0-9178-01623c042625
-- title:
--   Pend: adj level
-- statement:
--   The Pend construction uses the adj level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L225-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/OrbitSumStabilizer.lean#L225-L249

import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Definitions.hex_65.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_OrbitSumStabilizer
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
open Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {P : Places p O Kf} (C : Level P) (v : Fin P.nV) (i : ℕ)

theorem Formalism.L2.G.Pend.adj_level {K : Type} [Field K] [CharZero K] (Rc : Finset P.Tup) (hlat : ∀ L ∈ Rc, P.IsLatTup L)
    (hex : ∀ L, P.IsLatTup L → ∃! L0, L0 ∈ Rc ∧ ∃ γ : C.Γ, L = C.smul γ L0)
    (hst : ∀ L, P.IsLatTup L → 0 < Nat.card {γ : C.Γ // C.smul γ L = L})
    (φ : P.Tup → P.Tup → K) (hφ : ∀ (γ : C.Γ) L L1, φ (C.smul γ L) (C.smul γ L1) = φ L L1) :
    ∑ L ∈ Rc, (Nat.card {γ : C.Γ // C.smul γ L = L} : K)⁻¹ *
        ∑ᶠ (A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) (_ : IsEdge p (P.n' v) i ⟨L v, A⟩),
          φ L (Function.update L v A) =
      ∑ L1 ∈ Rc, (Nat.card {γ : C.Γ // C.smul γ L1 = L1} : K)⁻¹ *
        ∑ᶠ (A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)) (_ : IsEdge p (P.n' v) i ⟨A, L1 v⟩),
          φ (Function.update L1 v A) L1 := by sorry
