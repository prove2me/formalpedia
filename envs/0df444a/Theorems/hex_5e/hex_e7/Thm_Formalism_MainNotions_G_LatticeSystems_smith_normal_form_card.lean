-- Prove2me | Theorems.hex_5e.hex_e7.Thm_Formalism_MainNotions_G_LatticeSystems_smith_normal_form_card
-- name    : Formalism.MainNotions.G.LatticeSystems.smith_normal_form_card
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:47:57.815956+00:00
-- url     : https://prove2.me/theorems/5ee72b97-905f-578b-b77d-71ea85580273
-- title:
--   Lattice Systems: smith normal form card
-- statement:
--   The Lattice Systems construction uses the smith normal form card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1989-L2034
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1989-L2034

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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.smith_normal_form_card {W : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] (p k : ℕ) (hp0 : (p : W) ≠ 0)
    (N : Submodule W (Fin k → W)) (hpN : ∀ x, (p : W) • x ∈ N) :
    ∃ (bT : Module.Basis (Fin k) W (Fin k → W)) (a : Fin k → W),
      N = Submodule.span W (Set.range fun i => a i • bT i) ∧ (∀ i, a i ∣ (p : W)) ∧
      Nat.card ((Fin k → W) ⧸ N) = ∏ i, Nat.card (W ⧸ Ideal.span {a i}) := by sorry
