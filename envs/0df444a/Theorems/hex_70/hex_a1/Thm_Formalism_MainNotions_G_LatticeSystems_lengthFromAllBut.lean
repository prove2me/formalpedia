-- Prove2me | Theorems.hex_70.hex_a1.Thm_Formalism_MainNotions_G_LatticeSystems_lengthFromAllBut
-- name    : Formalism.MainNotions.G.LatticeSystems.lengthFromAllBut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:46.800056+00:00
-- url     : https://prove2.me/theorems/70a138cf-75a9-5c80-ab1a-01c3988cb402
-- title:
--   Lattice Systems: length From All But
-- statement:
--   The Lattice Systems construction uses the length From All But property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L654-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L654-L691

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open Formalism.G0

theorem Formalism.MainNotions.G.LatticeSystems.lengthFromAllBut {R X : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup X] [Module R X] (a : R) (ha : a ≠ 0) (M N : Submodule R X)
    [Module.Free R M] [Module.Finite R M] (d : ℕ) (hd : Module.finrank R M = d)
    (τ S V : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (h1 : ∀ β < V, ∃ C : Finset X, (↑C : Set X) ⊆ M ∧ (C.card : ℝ) ≤ d * s ^ (β + 1) ∧
      ∀ x ∈ M, a ^ (τ + β * S) • x ∈ N ⊔ Submodule.span R (↑C : Set X))
    (h2 : Formalism.G0.AllButLE a M N 0 (V * S)) :
    ∃ ℓ : ℕ, Module.length R (↥M ⧸ Submodule.comap M.subtype (N ⊓ (Ideal.span {a ^ τ}) • M)) = ℓ ∧
      (ℓ : ℝ) ≤ ((Module.length R (R ⧸ Ideal.span {a})).toNat : ℝ) * ((d : ℝ) * τ + 2 * S * s * d) := by sorry
