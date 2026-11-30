-- Prove2me | Theorems.hex_7f.hex_4f.Thm_Formalism_MainNotions_G_LatticeSystems_fn_mem
-- name    : Formalism.MainNotions.G.LatticeSystems.fn_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:46:47.406058+00:00
-- url     : https://prove2.me/theorems/7f4ff70d-5a1a-5fff-97a5-70f6cda97da0
-- title:
--   Lattice Systems: fn mem
-- statement:
--   The Lattice Systems construction uses the fn mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2307-L2316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2307-L2316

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.fn_mem (G : GAtP p) {F : G.Fn} (hF : F ∈ G.Mna) (i : G.comp) :
    (∀ L, G.P.IsLatTup L → F i L ∈ G.P.Htup L) ∧ (∀ L, ¬ G.P.IsLatTup L → F i L = 0) ∧
      ∀ (γ : (G.lev i).Γ) (L : G.P.Tup),
        F i ((G.lev i).smul γ L) = ((G.lev i).χ γ : G.O) • (G.lev i).actX γ (F i L) := by sorry
