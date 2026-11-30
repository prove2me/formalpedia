-- Prove2me | Theorems.hex_71.hex_3c.Thm_Formalism_MainNotions_G_LatticeSystems_la_sigma_pow
-- name    : Formalism.MainNotions.G.LatticeSystems.la_sigma_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:35:16.799674+00:00
-- url     : https://prove2.me/theorems/713c2594-fb10-5501-8a3d-027af0d8ccaf
-- title:
--   Lattice Systems: la sigma pow
-- statement:
--   The Lattice Systems construction uses the la sigma pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1256-L1265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1256-L1265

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.G.LatticeSystems.la_sigma_pow {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] (σ : Qq ≃+* Qq)
    (hσ : ∀ x : W, ∃ y : W, σ (algebraMap W Qq x) = algebraMap W Qq y) (s : ℕ) (x : W) :
    ∃ y : W, (σ ^ s) (algebraMap W Qq x) = algebraMap W Qq y := by sorry
