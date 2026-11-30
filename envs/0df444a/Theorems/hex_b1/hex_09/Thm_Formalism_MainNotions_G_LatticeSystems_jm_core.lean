-- Prove2me | Theorems.hex_b1.hex_09.Thm_Formalism_MainNotions_G_LatticeSystems_jm_core
-- name    : Formalism.MainNotions.G.LatticeSystems.jm_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:07.366422+00:00
-- url     : https://prove2.me/theorems/b109b6d9-41be-5beb-971c-c0fd7548993e
-- title:
--   Lattice Systems: jm core
-- statement:
--   The Lattice Systems construction uses the jm core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3593-L3667
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3593-L3667

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {O Kf V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf] [AddCommGroup V] [Module Kf V] [Module O V] [IsScalarTower O Kf V]

theorem Formalism.MainNotions.G.LatticeSystems.jm_core {I : Type} [Finite I] (b0 : Module.Basis I Kf V) (c : O) (hc : c ≠ 0) (P : Submodule O V)
    (hPH : P ≤ Submodule.span O (Set.range b0)) (hHP : ∀ x ∈ Submodule.span O (Set.range b0), c • x ∈ P)
    (N' : Submodule O (Module.Dual Kf V))
    (hpair : ∀ φ ∈ N', ∀ x ∈ P, φ x ∈ Set.range (algebraMap O Kf))
    {K n : ℕ} (f : Fin K → V) (hf : ∀ k, f k ∈ P) (q : O) (hq : q ≠ 0)
    (u : (Fin n → O) →ₗ[O] N') (M : Matrix (Fin n) (Fin K) O)
    (hu : ∀ (x : Fin n → O) (j : Fin n),
      ∑ i, algebraMap O Kf (M j i) * (u x : Module.Dual Kf V) (f i) = algebraMap O Kf (q * x j)) :
    ∃ (b : Fin (Module.finrank Kf V) → V) (bad : Finset (Fin (Module.finrank Kf V))),
      P = Submodule.span O (Set.range b) ∧ bad.card + n ≤ Module.finrank Kf V ∧
      ∀ a, a ∉ bad → q • b a ∈ Submodule.span O (Set.range f) := by sorry
